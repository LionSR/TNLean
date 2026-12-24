/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Symmetry.Phases.ConjugationEvenRankEquivalence
public import TNLean.MPS.Examples.Shift.ShiftTilde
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

* Both tensors fall into Case I of Proposition `corconj` and are equivalent under conjugation
  symmetry for every positive local dimension $d$ (blocking two sites suffices, without
  nontrivial ancillas).
* Through Lemma `lemma:sym-trafo-swap`, the swap-transformed tensors $\widetilde U_1$ and
  $\widetilde U_2$ have real two-site decompositions with gates $(\mathbb S, I\otimes I)$ and
  $(I\otimes I, \mathbb S)$, where $\det(\mathbb S) = (-1)^{d(d-1)/2}$. Whenever $d \bmod 4 \neq 2$,
  Theorem `conjphs` (for odd $d$) or the ``if'' direction of Theorem `prop:conjsym-strict-equiv`
  (for $4 \mid d$) yields strict equivalence under conjugation between $\widetilde U_1$ and
  $\widetilde U_2$, and hence between $U_1$ and $U_2$.
* When $d \equiv 2, 3 \pmod 4$, $\det(\widetilde U_1^{(1)}) = \det(\widetilde U_2^{(1)}) = -1
  \neq 1 = \det(U_1^{(1)})$, so neither $\widetilde U_1$ nor $\widetilde U_2$ is strictly
  equivalent to the trivial phase $U_1$ under conjugation.

**Local fix (equivalence for `d = 4k + 2`):** Proposition `prop:eqiv-U1-U2-conjugate` also claims
that $U_1$ and $U_2$ are not strictly equivalent under conjugation when $d = 4k + 2$. The claim
rests on the ``only if'' direction of Theorem `prop:conjsym-strict-equiv` and is false: canonical
tensors with the standard-form gates $(\mathbb S, 1)$ and $(1, \mathbb S)$ are strictly equivalent
under conjugation for every $d > 0$,
`MPOTensor.swapStandardForm_strictlyEquivalentUnderSymmetry_conjugation`. See
`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.

## Main results

* `Matrix.det_swapMatrix`: $\det(\mathbb S) = (-1)^{d(d-1)/2}$.
* `MPOTensor.shiftExampleTildeU₁_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleTildeU₂`,
  `MPOTensor.shiftExampleU₁_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleU₂`: strict
  conjugation equivalence whenever $d \bmod 4 \neq 2$.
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

/-! ### Determinant of the factor swap -/

section SwapDeterminant

private theorem sign_prodComm (d : ℕ) :
    Equiv.Perm.sign (Equiv.prodComm (Fin d) (Fin d)) = (-1 : ℤˣ) ^ (d * (d - 1) / 2) := by
  let e : Function.fixedPoints (Equiv.prodComm (Fin d) (Fin d)) ≃ Fin d :=
    { toFun := fun x ↦ x.val.1
      invFun := fun a ↦ ⟨(a, a), rfl⟩
      left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl (congrArg Prod.fst h).symm)
      right_inv := fun _ ↦ rfl }
  rw [Equiv.Perm.sign_of_pow_two_eq_one (by ext x <;> rfl), Fintype.card_congr e,
    Fintype.card_prod, Fintype.card_fin, Nat.mul_sub_one]

/-- **Determinant of the two-spin swap operator.** On $\mathbb C^d \otimes \mathbb C^d$, the swap
exchanges the $d(d-1)/2$ unordered pairs of distinct basis states, so
$\det(\mathbb S) = (-1)^{d(d-1)/2}$.

Source: arXiv:1703.09188, proof of Proposition `prop:eqiv-U1-U2-conjugate`, line 2180. -/
theorem Matrix.det_swapMatrix (d : ℕ) :
    (Matrix.swapMatrix d).det = (-1 : ℂ) ^ (d * (d - 1) / 2) := by
  have hsub : Matrix.swapMatrix d =
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).submatrix
        (Equiv.prodComm (Fin d) (Fin d)) id := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp [Matrix.swapMatrix_apply, Matrix.one_apply, and_comm]
  rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one, sign_prodComm]
  push_cast
  rfl

/-- The swap determinant equals $1$ whenever $d \equiv 0$ or $1 \pmod 4$.

Source: arXiv:1703.09188, proof of Proposition `prop:eqiv-U1-U2-conjugate`, lines 2180--2190. -/
theorem Matrix.det_swapMatrix_eq_one_of_mod_four {d : ℕ} (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (Matrix.swapMatrix d).det = 1 := by
  rw [Matrix.det_swapMatrix]
  refine Even.neg_one_pow ?_
  obtain ⟨q, rfl | rfl⟩ : ∃ q, d = 4 * q ∨ d = 4 * q + 1 := ⟨d / 4, by omega⟩
  · exact ⟨q * (4 * q - 1), by rw [mul_assoc]; omega⟩
  · exact ⟨q * (4 * q + 1), by rw [Nat.add_sub_cancel]; ring_nf; omega⟩

/-- The swap determinant equals $-1$ whenever $d \equiv 2$ or $3 \pmod 4$.

Source: arXiv:1703.09188, proof of Proposition `prop:eqiv-U1-U2-conjugate`, lines 2180--2196. -/
theorem Matrix.det_swapMatrix_eq_neg_one_of_mod_four {d : ℕ} (hd : d % 4 = 2 ∨ d % 4 = 3) :
    (Matrix.swapMatrix d).det = -1 := by
  rw [Matrix.det_swapMatrix]
  refine Odd.neg_one_pow ?_
  obtain ⟨q, rfl | rfl⟩ : ∃ q, d = 4 * q + 2 ∨ d = 4 * q + 3 := ⟨d / 4, by omega⟩
  · exact ⟨4 * q ^ 2 + 3 * q, by
      rw [show 4 * q + 2 - 1 = 4 * q + 1 by omega]; ring_nf; omega⟩
  · exact ⟨4 * q ^ 2 + 5 * q + 1, by
      rw [show 4 * q + 3 - 1 = 4 * q + 2 by omega]; ring_nf; omega⟩

end SwapDeterminant

namespace MPOTensor

/-! ### Case I and real standard-form gates of `U1Tilde` and `U2Tilde` -/

private theorem map_star_one_pair (d : ℕ) :
    (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).map (starRingEnd ℂ) = 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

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

/-! ### Strict conjugation equivalence when `d % 4 ≠ 2` -/

/-- **Strict conjugation equivalence of $\widetilde U_1$ and $\widetilde U_2$ for
$d \not\equiv 2 \pmod 4$.** When $d$ is odd, $\det(\widetilde u_1 \widetilde v_1) =
\det(\mathbb S) = \det(\widetilde u_2 \widetilde v_2)$ and Theorem `conjphs` applies. When
$4 \mid d$, both gates are real with $\det(\mathbb S) = 1$ and the ``if'' direction of Theorem
`prop:conjsym-strict-equiv` applies.

Source: arXiv:1703.09188, proof of Proposition `prop:eqiv-U1-U2-conjugate`, lines 2175--2191. -/
theorem shiftExampleTildeU₁_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleTildeU₂
    (d : ℕ) [NeZero d] (hd : d % 4 ≠ 2) :
    StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin (d * d)))
      (shiftExampleTildeU₁ d) (shiftExampleTildeU₂ d) (Equiv.refl _) := by
  let eP : Fin (d * d) ≃ (Fin 2 → Fin d) := (shiftPairPhysicalEquiv d).symm
  have hre₁ : reindexPhysical eP
      (reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleTildeU₁ d)) =
      shiftExampleTildeU₁ d :=
    reindexPhysical_symm_reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleTildeU₁ d)
  have hre₂ : reindexPhysical eP
      (reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleTildeU₂ d)) =
      shiftExampleTildeU₂ d :=
    reindexPhysical_symm_reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleTildeU₂ d)
  obtain ⟨hU₂⟩ := shiftExampleU₂_canonicalFormII d
  have hcf₁ : MPTensor.IsMPUCanonicalForm (shiftExampleTildeU₁ d) :=
    isMPUCanonicalForm_ketLeftMul _ (shiftExampleU₁CanonicalFormII d).isMPUCanonicalForm _
      (shiftPhysicalSwap_mem_unitaryGroup d)
  have hcf₂ : MPTensor.IsMPUCanonicalForm (shiftExampleTildeU₂ d) :=
    isMPUCanonicalForm_ketLeftMul _ hU₂.isMPUCanonicalForm _
      (shiftPhysicalSwap_mem_unitaryGroup d)
  have hc_of_real : ∀ {D : ℕ} {U : MPOTensor (d * d) D}, mapStar U = U →
      ∀ N : ℕ, 0 < N →
        mpo (reindexPhysical (shiftPairPhysicalEquiv d) (ketLeftMul U (shiftPhysicalSwap d))) N =
          (mpo (reindexPhysical (shiftPairPhysicalEquiv d) (ketLeftMul U (shiftPhysicalSwap d)))
            N).map (starRingEnd ℂ) := by
    intro D U hU N hN
    have hinvU : IsInvariantUnderSymmetry (conjugationSymmetry (Fin (d * d))) U := fun M _ ↦ by
      change (mpo U M).map (starRingEnd ℂ) = mpo U M
      rw [← mpo_map_star, hU]
    have hinvT := (isInvariantUnderSymmetry_conjugation_ketLeftMul_swap_iff U).mp hinvU
    exact (isInvariantUnderSymmetry_conjugation_reindexPhysical
      (shiftPairPhysicalEquiv d) hinvT hN).symm
  rcases Nat.even_or_odd d with heven | hodd
  · have hmod0 : d % 4 = 0 := by
      obtain ⟨k, rfl⟩ := heven
      omega
    have hdetS : (Matrix.swapMatrix d).det = 1 :=
      Matrix.det_swapMatrix_eq_one_of_mod_four (Or.inl hmod0)
    have h := strictlyEquivalentUnderSymmetry_conjugation_reindexPhysical_of_det_eq_of_even
      eP (hre₁.symm ▸ hcf₁) (hre₂.symm ▸ hcf₂)
      (shiftExampleTildeU₁StandardForm d) (shiftExampleTildeU₂StandardForm d) heven heven
      (Or.inl ⟨map_star_swapMatrix d, map_star_one_pair d,
        map_star_one_pair d, map_star_swapMatrix d⟩)
      (Equiv.refl (Fin d × Fin d)) ?_ ?_
    · rwa [hre₁, hre₂] at h
    · simp [hdetS]
    · have h1 : ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).submatrix id
          ((Equiv.refl (Fin d × Fin d)).symm.trans (Equiv.prodComm (Fin d) (Fin d)))) =
          Matrix.swapMatrix d := by
        ext ⟨a, b⟩ ⟨c, e⟩
        simp [Matrix.one_apply, Matrix.swapMatrix_apply]
      have h2 : ((Matrix.swapMatrix d).submatrix id
          ((Equiv.refl (Fin d × Fin d)).symm.trans (Equiv.prodComm (Fin d) (Fin d)))) = 1 := by
        ext ⟨a, b⟩ ⟨c, e⟩
        simp [Matrix.one_apply, Matrix.swapMatrix_apply]
      rw [h1, h2, hdetS, Matrix.det_one]
  · have h := strictlyEquivalentUnderSymmetry_conjugation_reindexPhysical_of_det_mul_eq
      eP (hre₁.symm ▸ hcf₁) (hre₂.symm ▸ hcf₂)
      (hc_of_real shiftExampleU₁_mapStar) (hc_of_real shiftExampleU₂_mapStar)
      (shiftExampleTildeU₁StandardForm d) (shiftExampleTildeU₂StandardForm d) (Or.inl hodd)
      (by simp)
    change StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin (d * d)))
      (reindexPhysical eP (reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleTildeU₁ d)))
      (reindexPhysical eP (reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleTildeU₂ d)))
      (Equiv.refl _) at h
    rwa [hre₁, hre₂] at h

/-- **Strict conjugation equivalence of $U_1$ and $U_2$ for $d \not\equiv 2 \pmod 4$.**
Transported from $\widetilde U_1$ and $\widetilde U_2$ by Lemma `lemma:sym-trafo-swap`.

Source: arXiv:1703.09188, Proposition `prop:eqiv-U1-U2-conjugate`, lines 2164--2191. -/
theorem shiftExampleU₁_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleU₂
    (d : ℕ) [NeZero d] (hd : d % 4 ≠ 2) :
    StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin (d * d)))
      (shiftExampleU₁ d) (shiftExampleU₂ d) (Equiv.refl _) :=
  (strictlyEquivalentUnderSymmetry_conjugation_ketLeftMul_swap_iff
    (shiftExampleU₁ d) (shiftExampleU₂ d)).mpr
    (shiftExampleTildeU₁_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleTildeU₂ d hd)

/-! ### Stabilized Case-I conjugation equivalence for every positive `d` -/

/-- **Stabilized conjugation equivalence of $U_1$ and $U_2$.** For every positive local dimension
$d$, $U_1$ and $U_2$ lie in Case I and are equivalent under conjugation symmetry (blocking two
sites with trivial ancillas suffices).

Source: arXiv:1703.09188, Proposition `prop:eqiv-U1-U2-conjugate`, lines 2169--2171. -/
theorem shiftExampleU₁_equivalentUnderSymmetry_conjugation_shiftExampleU₂ (d : ℕ) [NeZero d] :
    EquivalentUnderSymmetry conjugationSymmetryFamily (shiftExampleU₁ d) (shiftExampleU₂ d) := by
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
    EquivalentUnderSymmetry conjugationSymmetryFamily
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
