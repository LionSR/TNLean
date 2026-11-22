/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.GroupedWindowBounds
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.SpectatorTransport
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.WholeIncrementSpectatorTransport

/-!
# Open-chain coercivity from grouped martingale differences

The filtration advances by \(p\) sites and the parent interaction has range
\(2p\). The local martingale window is therefore one parent interaction.
This gives constants one in conditions C1 and C2 and an overlap width of one
in the grouped index.

Theorem 2.1 has distinct parts: (i) assumes C1--C3 at a single length,
whereas (ii) assumes C1-prime, C2 and C3-prime and concludes the grouped
estimate for \(N=l_0 M\). The latter is printed at lines 1131--1136 of
`References/cond-mat_9410110/main.tex` (theorem `gapestimate`).

## References

* Nachtergaele, arXiv:cond-mat/9410110, conditions C1-prime and C3-prime,
  lines 1095--1120, and Theorem 2.1(ii), lines 1131--1136.

## Spectator extension of a grouped martingale error

Extending a chain by sites to its right does not increase the norm of a suffix
kernel projection composed with a difference of two prefix kernel projections.
All three Hamiltonians act trivially on the added sites; their kernel
projections therefore extend fiberwise. No injectivity assumption is needed.

This is the fixed-volume passage for the grouped martingale estimate in
Nachtergaele, arXiv:cond-mat/9410110, condition C3-prime and Theorem 2.1(ii).

## Grouped C3 from whole-interval projector errors

An open-chain kernel identity identifies the prefix ground projections with
matrix-product boundary spaces. A bound on the three-interval projector error
then bounds the grouped martingale product after adjoining right spectators.
The first two grouped indices vanish identically.

This is the passage from Nachtergaele's projector estimate in Section 6 to
condition C3-prime, arXiv:cond-mat/9410110, lines 1095--1107.
-/

section

open scoped BigOperators ComplexOrder InnerProductSpace

namespace MPSTensor

variable {d D : ℕ}

/-- The first grouped difference vanishes: neither the empty prefix nor the
length-\(p\) prefix contains a range-\(2p\) interaction. This discharges the
first index of the full-range martingale estimate. -/
theorem grouped_martingaleDifference_zero (A : MPSTensor d D)
    {p N : ℕ} (hp : 0 < p) :
    (groupedNestedGroundProjectionsES A p N).martingaleDifference 0 = 0 := by
  simp only [FrustrationFree.NestedGroundProjections.martingaleDifference,
    groupedNestedGroundProjectionsES, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  rw [openPrefixGroundProjectionES_eq_one_of_lt A (by omega),
    openPrefixGroundProjectionES_eq_one_of_lt A (by omega), sub_self]

/-- At the first complete grouped window, the local ground projection
annihilates the grouped martingale difference by idempotence. -/
theorem groupedIntervalGroundProjectionES_comp_martingaleDifference_one
    (A : MPSTensor d D) {p N : ℕ} (hp : 0 < p) (hPN : 2 * p ≤ N) :
    (groupedIntervalGroundProjectionES A p N 1).comp
      ((groupedNestedGroundProjectionsES A p N).martingaleDifference 1) = 0 := by
  have hQ : groupedIntervalGroundProjectionES A p N 1 =
      openPrefixGroundProjectionES A (2 * p) N (2 * p) := by
    simp only [groupedIntervalGroundProjectionES, openPrefixGroundProjectionES,
      show p * (1 + 1) = 2 * p by omega,
      openPrefixParentHamiltonianES_eq_openSuffixParentHamiltonianES_at_endpoint
        A (by omega : 0 < 2 * p) hPN]
  simp only [hQ, FrustrationFree.NestedGroundProjections.martingaleDifference,
    groupedNestedGroundProjectionsES,
    show p * (1 + 1) = 2 * p by omega,
    openPrefixGroundProjectionES_eq_one_of_lt A (by omega : p < 2 * p),
    ← Module.End.mul_eq_comp, mul_one]
  rw [mul_sub, mul_one]
  exact sub_eq_zero.mpr
    ((fixedAmbientNestedGroundProjectionsES A (2 * p) N).isSymmetricProjection
      (2 * p)).isIdempotentElem.eq.symm

/-- The grouped C3 bound needs verification only from the second grouped
index onwards. The omitted products vanish identically. -/
theorem grouped_martingaleDifference_norm_le_of_two_le
    (A : MPSTensor d D) {p N M : ℕ} (hp : 0 < p) (hPN : 2 * p ≤ N)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hC3 : ∀ n, 2 ≤ n → n < M →
      ‖LinearMap.toContinuousLinearMap
        ((groupedIntervalGroundProjectionES A p N n).comp
          ((groupedNestedGroundProjectionsES A p N).martingaleDifference n))‖ ≤ ε) :
    ∀ n ∈ Finset.range M,
      ‖LinearMap.toContinuousLinearMap
        ((groupedIntervalGroundProjectionES A p N n).comp
          ((groupedNestedGroundProjectionsES A p N).martingaleDifference n))‖ ≤ ε := by
  intro n hn
  rcases n with _ | n
  · simpa only [grouped_martingaleDifference_zero A hp, LinearMap.comp_zero,
      map_zero, norm_zero] using hε
  · rcases n with _ | n
    · simpa only [Nat.zero_add,
        groupedIntervalGroundProjectionES_comp_martingaleDifference_one A hp hPN,
        map_zero, norm_zero] using hε
    · exact hC3 _ (by omega) (Finset.mem_range.mp hn)

/-- The grouped martingale estimate for the range-\(2p\) open parent
Hamiltonian. Conditions C1 and C2 have constants one; the active grouped
window has two indices, giving the coefficient \((1-\epsilon\sqrt2)^2\).
This is the chosen-range specialization of Nachtergaele's Theorem 2.1(ii),
arXiv:cond-mat/9410110, lines 1131--1136. -/
theorem openParentHamiltonianES_norm_gap_of_grouped_c3
    (A : MPSTensor d D) {p M : ℕ} (hp : 0 < p) (hM : 2 ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) (hεlt : ε < 1 / Real.sqrt 2)
    (hC3 : ∀ n ∈ Finset.range M,
      ‖LinearMap.toContinuousLinearMap
        ((groupedIntervalGroundProjectionES A p (p * M) n).comp
          ((groupedNestedGroundProjectionsES A p (p * M)).martingaleDifference n))‖ ≤ ε) :
    ∀ v ∈ (LinearMap.ker (openParentHamiltonianES A (2 * p) (p * M)))ᗮ,
      (1 - ε * Real.sqrt 2) ^ 2 * ‖v‖ ≤
        ‖openParentHamiltonianES A (2 * p) (p * M) v‖ := by
  have hgap :=
    FrustrationFree.NestedGroundProjections.norm_lower_bound_of_nachtergaele_c1_c3_full_range
      (groupedNestedGroundProjectionsES A p (p * M))
      (groupedIntervalGroundProjectionES A p (p * M))
      (fun n ↦ openSuffixParentHamiltonianES A (2 * p) (2 * p) (p * M) (p * (n + 1)))
      (openParentHamiltonianES A (2 * p) (p * M)) M 1
      (show openPrefixGroundProjectionES A (2 * p) (p * M) 0 = 1 from
        openPrefixGroundProjectionES_eq_one_of_lt A (by omega))
      (γ := (1 : ℝ)) (d := (1 : ℝ)) (ε := ε)
      (by norm_num) (by norm_num) hε (by simpa using hεlt)
      (fun _ _ ↦ Submodule.isSymmetricProjection_starProjection _)
      (fun _ _ _ hout ↦ grouped_martingaleDifference_commute A hp (by nlinarith) hout)
      (fun x ↦ by simpa only [one_mul] using grouped_openParentHamiltonianES_C1 A hp x)
      (fun n hn x ↦ by simpa only [one_mul] using
        grouped_openSuffixParentHamiltonianES_C2 A hp (Finset.mem_range.mp hn) x)
      hC3 (openParentHamiltonianES_isPositive A (2 * p) (p * M))
      (by simp only [groupedNestedGroundProjectionsES, openPrefixGroundProjectionES,
        Submodule.range_starProjection,
        openPrefixParentHamiltonianES_self_eq_openParentHamiltonianES])
  simpa only [Nat.reduceAdd, Nat.cast_ofNat, div_one, one_mul] using hgap

end MPSTensor

end

section

namespace MPSTensor

variable {d D : ℕ}

/-- Adding right spectator sites does not increase the norm of the grouped
martingale expression. The active suffix ends at the full active volume, and
both prefix endpoints lie within that volume. This is the fixed-volume
extension of Nachtergaele's condition C3-prime, arXiv:cond-mat/9410110,
lines 1095--1104. -/
theorem norm_suffixGroundProjection_comp_prefixDifference_le_active
    (A : MPSTensor d D) {R l n r p : ℕ} (hR : 0 < R) (hp : p ≤ n) :
    ‖LinearMap.toContinuousLinearMap
      (((LinearMap.ker
        (openSuffixParentHamiltonianES A R l (n + r) n)).starProjection.toLinearMap).comp
        (openPrefixGroundProjectionES A R (n + r) p -
          openPrefixGroundProjectionES A R (n + r) n))‖ ≤
      ‖LinearMap.toContinuousLinearMap
        (((LinearMap.ker (openSuffixParentHamiltonianES A R l n n)).starProjection.toLinearMap).comp
          (openPrefixGroundProjectionES A R n p - openPrefixGroundProjectionES A R n n))‖ := by
  let U := rightSpectatorConfigLinearIsometryEquiv d n r
  have hP (q : ℕ) (hq : q ≤ n) :
      U.toLinearEquiv.conj
          (LinearMap.ker (openPrefixParentHamiltonianES A R (n + r) q)).starProjection.toLinearMap =
        (ContinuousLinearMap.rightFiberwiseMap (S := Cfg d r)
          (LinearMap.ker (openPrefixParentHamiltonianES A R n q)).starProjection).toLinearMap :=
    ker_starProjection_conj_of_rightFiberwiseMap _ _
      (openPrefixParentHamiltonianES_conj_rightSpectatorConfigLinearIsometryEquiv
        A (r := r) hR hq)
  have hQ :
      U.toLinearEquiv.conj (LinearMap.ker
          (openSuffixParentHamiltonianES A R l (n + r) n)).starProjection.toLinearMap =
        (ContinuousLinearMap.rightFiberwiseMap (S := Cfg d r)
          (LinearMap.ker (openSuffixParentHamiltonianES A R l n n)).starProjection).toLinearMap :=
    ker_starProjection_conj_of_rightFiberwiseMap _ _
      (openSuffixParentHamiltonianES_conj_rightSpectatorConfigLinearIsometryEquiv
        A (l := l) (n := n) (r := r) hR le_rfl)
  have hprod : U.toLinearEquiv.conj
      (((LinearMap.ker
        (openSuffixParentHamiltonianES A R l (n + r) n)).starProjection.toLinearMap).comp
        (openPrefixGroundProjectionES A R (n + r) p -
          openPrefixGroundProjectionES A R (n + r) n)) =
      (ContinuousLinearMap.rightFiberwiseMap (S := Cfg d r)
        ((LinearMap.ker (openSuffixParentHamiltonianES A R l n n)).starProjection.comp
          ((LinearMap.ker (openPrefixParentHamiltonianES A R n p)).starProjection -
            (LinearMap.ker
              (openPrefixParentHamiltonianES A R n n)).starProjection))).toLinearMap := by
    simp only [LinearEquiv.conj_comp, map_sub, openPrefixGroundProjectionES,
      hQ, hP p hp, hP n le_rfl]
    rw [← ContinuousLinearMap.toLinearMap_sub, ← ContinuousLinearMap.toLinearMap_comp,
      ← ContinuousLinearMap.rightFiberwiseMap_sub, ContinuousLinearMap.rightFiberwiseMap_comp]
  exact (ContinuousLinearMap.norm_conj_linearIsometryEquiv U _).symm.trans_le
    ((congrArg (fun f ↦ ‖LinearMap.toContinuousLinearMap f‖) hprod).trans_le
      (ContinuousLinearMap.norm_rightFiberwiseMap_le _))

end MPSTensor

end

section

open scoped ComplexOrder

namespace MPSTensor

variable {d D : ℕ}

/-- A uniform three-interval projector error implies grouped C3 for the
range-\(2p\) parent Hamiltonian. The open-chain kernel identities are required
only from the interaction length onwards. This is Nachtergaele's condition
C3-prime with increment and overlap both equal to \(p\). -/
theorem grouped_martingaleDifference_norm_le_of_projector_defect
    (A : MPSTensor d D) {p M : ℕ} (hp : 0 < p) (hM : 2 ≤ M)
    (hKernel : ∀ n, 2 * p ≤ n →
      LinearMap.ker (openParentHamiltonianES A (2 * p) n) = groundSpaceES A n)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hDefect : ∀ K : ℕ,
      ‖(groundSpaceES A (K + p + p)).starProjection -
        (leftBoundaryMapES A (K + p) p).range.starProjection.comp
          (reassocTailBoundaryMapES A K p p).range.starProjection‖ ≤ ε) :
    ∀ n ∈ Finset.range M,
      ‖LinearMap.toContinuousLinearMap
        ((groupedIntervalGroundProjectionES A p (p * M) n).comp
          ((groupedNestedGroundProjectionsES A p (p * M)).martingaleDifference n))‖ ≤ ε := by
  apply grouped_martingaleDifference_norm_le_of_two_le A hp (by nlinarith) hε
  intro n hn2 hnM
  have hK : p * (n - 1) + p = p * n := by
    simpa only [Nat.mul_add, Nat.mul_one] using
      congrArg (p * ·) (Nat.sub_add_cancel (show 1 ≤ n by omega))
  have hactive := (norm_suffixProjection_comp_prefixDifference_eq_projector_defect
    A (K := p * (n - 1)) (L := p) (Q := p) (by omega)
    (by simpa only [← two_mul] using
      hKernel (p * (n - 1) + p) (by nlinarith [Nat.mul_le_mul_left p hn2]))
    (by simpa only [← two_mul] using
      hKernel (p * (n - 1) + p + p) (by nlinarith [Nat.mul_le_mul_left p hn2]))).trans_le
        (hDefect (p * (n - 1)))
  simp only [hK, ← two_mul] at hactive
  let F (N a b : ℕ) : ℝ :=
    ‖LinearMap.toContinuousLinearMap
      ((LinearMap.ker
        (openSuffixParentHamiltonianES A (2 * p) (2 * p) N b)).starProjection.toLinearMap.comp
        (openPrefixGroundProjectionES A (2 * p) N a - openPrefixGroundProjectionES A (2 * p) N b))‖
  change F (p * (n - 1) + p + p) (p * n) (p * n + p) ≤ ε at hactive
  rw [hK] at hactive
  have hspectator :
      F (p * n + p + (p * M - (p * n + p))) (p * n) (p * n + p) ≤
        F (p * n + p) (p * n) (p * n + p) :=
    norm_suffixGroundProjection_comp_prefixDifference_le_active A
      (R := 2 * p) (l := 2 * p) (n := p * n + p)
      (r := p * M - (p * n + p)) (p := p * n) (by omega) (by omega)
  have hbound : F (p * M) (p * n) (p * n + p) ≤ ε := by
    simpa only [Nat.add_sub_of_le (show p * n + p ≤ p * M by
      simpa only [Nat.mul_succ] using Nat.mul_le_mul_left p hnM)] using
        hspectator.trans hactive
  simpa only [F, groupedIntervalGroundProjectionES,
    FrustrationFree.NestedGroundProjections.martingaleDifference,
    groupedNestedGroundProjectionsES, Nat.mul_succ] using hbound

end MPSTensor

end
