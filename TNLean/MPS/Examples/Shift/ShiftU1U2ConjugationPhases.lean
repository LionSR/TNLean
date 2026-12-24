/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Symmetry.Phases.ConjugationEvenRankEquivalence
public import TNLean.MPS.Examples.Shift.ShiftTilde
public import TNLean.MPS.MPU.Symmetry.Phases.ConjugationEvenRankUnrestricted
import TNLean.MPS.Examples.Shift.ShiftConjugationPhases
import TNLean.MPS.Examples.Shift.SwapSymmetryStabilization
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationDeterminantInvariant
import TNLean.MPS.Examples.Shift.ShiftStandardForms
import TNLean.MPS.Examples.Shift.SwapSymmetryTransport
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationStrictEquivalence
import QICLean.Algebra.Kronecker.PiKronecker

/-!
# Conjugation phases of `U₁` and `U₂`

Proposition `prop:eqiv-U1-U2-conjugate` of arXiv:1703.09188 (lines 2158--2200) compares the
identity MPU $U_1^{(N)} = I^{\otimes N}$ and the counterpropagating shift
$U_2^{(N)} = T^{(N)\dagger}\otimes T^{(N)}$ under complex conjugation symmetry:

* Through Lemma `lemma:sym-trafo-swap`, the swap-transformed tensors $\widetilde U_1$ and
  $\widetilde U_2$ have real two-site decompositions with gates $(\mathbb S, I)$ and
  $(I, \mathbb S)$. Both lie in Case I and have the same product $\mathbb S$, so they are strictly
  equivalent under conjugation, and hence so are $U_1$ and $U_2$, for every positive $d$.
* They are therefore also equivalent under conjugation; blocking two sites without ancillas is
  given explicitly.
* When $d \equiv 2, 3 \pmod 4$, $\det(\widetilde U_1^{(1)}) = \det(\widetilde U_2^{(1)}) = -1
  \neq 1 = \det(U_1^{(1)})$, so neither $\widetilde U_1$ nor $\widetilde U_2$ is strictly
  equivalent to the trivial phase $U_1$ under conjugation.

**Local fix (equivalence for `d = 4k + 2`):** Proposition `prop:eqiv-U1-U2-conjugate` claims that
$U_1$ and $U_2$ are not strictly equivalent under conjugation when $d = 4k + 2$, where
$\det(\mathbb S) = -1$. The claim compares $\det(\widetilde u_1)$ with $\det(\widetilde u_2)$, which
is not an invariant of paths of MPUs, and is false. See
`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.

## Main results

* `MPOTensor.shiftExampleTildeU₁_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleTildeU₂`,
  `MPOTensor.shiftExampleU₁_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleU₂`: strict
  conjugation equivalence for every positive $d$.
* `MPOTensor.shiftExampleU₁_equivalentUnderSymmetry_conjugation_shiftExampleU₂`,
  `MPOTensor.shiftExampleTildeU₁_equivalentUnderSymmetry_conjugation_shiftExampleTildeU₂`:
  stabilized Case-I conjugation equivalence for every positive $d$.
* `MPOTensor.shiftExampleTildeU₁_not_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleU₁`,
  `MPOTensor.shiftExampleTildeU₂_not_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleU₁`:
  nontriviality of $\widetilde U_1$ and $\widetilde U_2$ for $d \equiv 2, 3 \pmod 4$.
-/

@[expose] public section

open scoped Matrix Kronecker
open Matrix

namespace MPOTensor

/-! ### Case I and real standard-form gates of `U1Tilde` and `U2Tilde` -/

/-- The two-site decomposition of $\widetilde U_1$ (gates $\widetilde u_1 = \mathbb S$,
$\widetilde v_1 = I \otimes I$) lies in Case I of Proposition `corconj`.

Source: arXiv:1703.09188, Proposition `prop:eqiv-U1-U2-conjugate`, lines 2175--2178. -/
theorem shiftExampleTildeU₁StandardForm_isConjugationCaseI (d : ℕ) :
    IsConjugationCaseI (Matrix.swapMatrix d) (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  ⟨1, 1, one_mem _, one_mem _, Matrix.transpose_one, Matrix.transpose_one,
    by simpa using map_star_swapMatrix d, by simp⟩

/-- The two-site decomposition of $\widetilde U_2$ (gates $\widetilde u_2 = I \otimes I$,
$\widetilde v_2 = \mathbb S$) lies in Case I of Proposition `corconj`.

Source: arXiv:1703.09188, Proposition `prop:eqiv-U1-U2-conjugate`, lines 2175--2178. -/
theorem shiftExampleTildeU₂StandardForm_isConjugationCaseI (d : ℕ) :
    IsConjugationCaseI (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (Matrix.swapMatrix d) :=
  ⟨1, 1, one_mem _, one_mem _, Matrix.transpose_one, Matrix.transpose_one,
    by simp, by simpa using map_star_swapMatrix d⟩

/-! ### Strict conjugation equivalence -/

/-- **Strict conjugation equivalence of $\widetilde U_1$ and $\widetilde U_2$.** Their gates
$(\mathbb S, I)$ and $(I, \mathbb S)$ are real and have the same product, so they are strictly
equivalent by the classification under conjugation
(`swapStandardForm_strictlyEquivalentUnderSymmetry_conjugation`).

Source: arXiv:1703.09188, proof of Proposition `prop:eqiv-U1-U2-conjugate`, lines 2175--2191. -/
theorem shiftExampleTildeU₁_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleTildeU₂
    (d : ℕ) [NeZero d] :
    StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin (d * d)))
      (shiftExampleTildeU₁ d) (shiftExampleTildeU₂ d) (Equiv.refl _) := by
  obtain ⟨hU₂⟩ := shiftExampleU₂_canonicalFormII d
  have hcf₁ : MPTensor.IsMPUCanonicalForm (shiftExampleTildeU₁ d) :=
    isMPUCanonicalForm_ketLeftMul _ (shiftExampleU₁CanonicalFormII d).isMPUCanonicalForm _
      (shiftPhysicalSwap_mem_unitaryGroup d)
  have hcf₂ : MPTensor.IsMPUCanonicalForm (shiftExampleTildeU₂ d) :=
    isMPUCanonicalForm_ketLeftMul _ hU₂.isMPUCanonicalForm _
      (shiftPhysicalSwap_mem_unitaryGroup d)
  have h := (swapStandardForm_strictlyEquivalentUnderSymmetry_conjugation
    ((MPTensor.isMPUCanonicalForm_reindexPhysical_iff (Equiv.prodCongr _ _)).2 hcf₁)
    ((MPTensor.isMPUCanonicalForm_reindexPhysical_iff (Equiv.prodCongr _ _)).2 hcf₂)
    (shiftExampleTildeU₁StandardForm d)
    (shiftExampleTildeU₂StandardForm d)).reindexPhysical_conjugation (shiftPairPhysicalEquiv d).symm
  exact (reindexPhysical_symm_reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleTildeU₁ d)) ▸
    (reindexPhysical_symm_reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleTildeU₂ d)) ▸ h

/-- **Strict conjugation equivalence of $U_1$ and $U_2$ for every positive `d`.** Transported from
$\widetilde U_1$ and $\widetilde U_2$ by Lemma `lemma:sym-trafo-swap`. The source asserts that
$U_1$ and $U_2$ are not strictly equivalent when $d = 4k + 2$; see the module docstring.

Source: arXiv:1703.09188, Proposition `prop:eqiv-U1-U2-conjugate`, lines 2164--2191. -/
theorem shiftExampleU₁_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleU₂
    (d : ℕ) [NeZero d] :
    StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin (d * d)))
      (shiftExampleU₁ d) (shiftExampleU₂ d) (Equiv.refl _) :=
  (strictlyEquivalentUnderSymmetry_conjugation_ketLeftMul_swap_iff
    (shiftExampleU₁ d) (shiftExampleU₂ d)).mpr
    (shiftExampleTildeU₁_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleTildeU₂ d)

/-! ### Stabilized Case-I conjugation equivalence for every positive `d` -/

/-- **Stabilized conjugation equivalence of $U_1$ and $U_2$.** For every positive local dimension
$d$, $U_1$ and $U_2$ lie in Case I and are equivalent under conjugation symmetry (blocking two
sites with trivial ancillas suffices).

Source: arXiv:1703.09188, Proposition `prop:eqiv-U1-U2-conjugate`, lines 2169--2171. -/
theorem shiftExampleU₁_equivalentUnderSymmetry_conjugation_shiftExampleU₂ (d : ℕ) [NeZero d] :
    EquivalentUnderSymmetry conjugationSymmetryFamily.at (shiftExampleU₁ d) (shiftExampleU₂ d) := by
  obtain ⟨hcf₂, hcf₁, D', hD₂, hD₁, hpath⟩ :=
    shiftExampleU₂_strictlyEquivalentUnderSymmetry_conjugation d
  have h12 : StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin (d * d)))
      ((shiftExampleU₁ d).blockOp 2) ((shiftExampleU₂ d).blockOp 2) (Equiv.refl _) :=
    ⟨hcf₁, hcf₂, D', hD₁, hD₂, hpath.symm⟩
  refine ⟨shiftExampleU₁_isMPU d, shiftExampleU₂_isMPU d, 2, 1, 1, by norm_num, by norm_num,
    by norm_num, Nat.coprime_one_left 1, rfl, ?_⟩
  rw [conjugationSymmetryFamily_at, conjugationSymmetry_block (by norm_num),
    tensorPhysicalId_one, tensorPhysicalId_one]
  have hba : blockedAncillaEquiv 2 (rfl : 1 * (d * d) = 1 * (d * d)) = Equiv.refl _ :=
    Equiv.ext fun _ ↦ funext fun _ ↦ rfl
  rw [hba]
  have hre : ∀ {E : ℕ} (W : MPOTensor (d * d) E),
      (reindexPhysical (finCongr (Nat.mul_one (d * d))) W).blockOp 2 =
        reindexPhysical (Equiv.arrowCongr (Equiv.refl (Fin 2)) (finCongr (Nat.mul_one (d * d))))
          (W.blockOp 2) := fun W ↦ by
    funext ⟨i, j⟩
    simp [reindexPhysical]
  rw [hre, hre]
  exact h12.reindexPhysical_conjugation _

/-- **Stabilized conjugation equivalence of $\widetilde U_1$ and $\widetilde U_2$.** For every
positive local dimension $d$, $\widetilde U_1$ and $\widetilde U_2$ are equivalent under
conjugation symmetry (blocking two sites with trivial ancillas suffices).

Source: arXiv:1703.09188, Proposition `prop:eqiv-U1-U2-conjugate`, lines 2169--2178, combined with
Lemma `lemma:sym-trafo-swap`. -/
theorem shiftExampleTildeU₁_equivalentUnderSymmetry_conjugation_shiftExampleTildeU₂
    (d : ℕ) [NeZero d] :
    EquivalentUnderSymmetry conjugationSymmetryFamily.at
      (shiftExampleTildeU₁ d) (shiftExampleTildeU₂ d) := by
  obtain ⟨-, -, k, pa, pb, hk, hpa, hpb, hcop, hphys, H⟩ :=
    shiftExampleU₁_equivalentUnderSymmetry_conjugation_shiftExampleU₂ d
  have hdd : 0 < d * d := Nat.mul_pos (NeZero.pos d) (NeZero.pos d)
  obtain rfl : pa = pb := Nat.eq_of_mul_eq_mul_right hdd hphys
  have hba : blockedAncillaEquiv k hphys = Equiv.refl _ :=
    Equiv.ext fun _ ↦ funext fun _ ↦ rfl
  rw [conjugationSymmetryFamily_at, conjugationSymmetry_block hk, hba] at H
  refine ⟨shiftExampleTildeU₁_isMPU d, shiftExampleTildeU₂_isMPU d, k, pa, pa, hk, hpa, hpb,
    hcop, hphys, ?_⟩
  rw [conjugationSymmetryFamily_at, conjugationSymmetry_block hk, hba]
  exact (strictlyEquivalentUnderSymmetry_ancillaSwapConjugation_iff
    (shiftExampleU₁ d) (shiftExampleU₂ d) pa k).mp H

/-! ### Nontriviality of `U1Tilde` and `U2Tilde` for `d ≡ 2, 3 (mod 4)` -/

private theorem det_mpo_one_shiftExampleTildeU₁ (d : ℕ) :
    (mpo (shiftExampleTildeU₁ d) 1).det = (Matrix.swapMatrix d).det := by
  rw [mpo_shiftExampleTildeU₁]
  let e : (Fin 1 → Fin (d * d)) ≃ Fin d × Fin d :=
    (Equiv.funUnique (Fin 1) (Fin (d * d))).trans finProdFinEquiv.symm
  have h : (Matrix.piKronecker fun _ : Fin 1 ↦ shiftPhysicalSwap d) =
      Matrix.reindex e.symm e.symm (Matrix.swapMatrix d) := by
    ext σ τ
    obtain ⟨⟨a₁, a₂⟩, ha⟩ := finProdFinEquiv.surjective (σ 0)
    obtain ⟨⟨b₁, b₂⟩, hb⟩ := finProdFinEquiv.surjective (τ 0)
    simp [e, Matrix.piKronecker_apply, Matrix.reindex_apply, ← ha, ← hb,
      shiftPhysicalSwap_apply, Matrix.swapMatrix_apply]
  rw [h, Matrix.det_reindex_self]

private theorem mpo_one_shiftExampleTildeU₂ (d : ℕ) :
    mpo (shiftExampleTildeU₂ d) 1 = mpo (shiftExampleTildeU₁ d) 1 := by
  have hrot : rotateConfig 1 d = 1 := by
    ext σ n
    have hn : n = 0 := Subsingleton.elim n 0
    subst hn
    simp [rotateConfig_apply]
  rw [mpo_shiftExampleTildeU₂, mpo_shiftExampleTildeU₁, hrot]
  simp [Matrix.permMatrix_one]

/-- When $d \equiv 2$ or $3 \pmod 4$, $\widetilde U_1$ is not strictly equivalent to the trivial
phase $U_1$ under conjugation, because $\det(\widetilde U_1^{(1)}) = \det(\mathbb S) = -1 \neq 1$.

Source: arXiv:1703.09188, proof and remarks after Proposition `prop:eqiv-U1-U2-conjugate`,
lines 2186 and 2193--2196. -/
theorem shiftExampleTildeU₁_not_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleU₁
    (d : ℕ) (hd : d % 4 = 2 ∨ d % 4 = 3) :
    ¬StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin (d * d)))
      (shiftExampleTildeU₁ d) (shiftExampleU₁ d) (Equiv.refl _) := by
  intro h
  have hdet := h.det_mpo_one_eq_of_conjugation
  rw [det_mpo_one_shiftExampleTildeU₁, Matrix.det_swapMatrix_eq_neg_one_of_mod_four hd,
    mpo_shiftExampleU₁, Matrix.det_one] at hdet
  norm_num at hdet

/-- When $d \equiv 2$ or $3 \pmod 4$, $\widetilde U_2$ is not strictly equivalent to the trivial
phase $U_1$ under conjugation, because $\det(\widetilde U_2^{(1)}) = \det(\mathbb S) = -1 \neq 1$.

Source: arXiv:1703.09188, proof and remarks after Proposition `prop:eqiv-U1-U2-conjugate`,
lines 2186 and 2193--2196. -/
theorem shiftExampleTildeU₂_not_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleU₁
    (d : ℕ) (hd : d % 4 = 2 ∨ d % 4 = 3) :
    ¬StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin (d * d)))
      (shiftExampleTildeU₂ d) (shiftExampleU₁ d) (Equiv.refl _) := by
  intro h
  have hdet := h.det_mpo_one_eq_of_conjugation
  rw [mpo_one_shiftExampleTildeU₂, det_mpo_one_shiftExampleTildeU₁,
    Matrix.det_swapMatrix_eq_neg_one_of_mod_four hd, mpo_shiftExampleU₁, Matrix.det_one] at hdet
  norm_num at hdet

end MPOTensor
