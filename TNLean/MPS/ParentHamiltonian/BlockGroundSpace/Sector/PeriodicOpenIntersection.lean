/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Irreducible.Periodic
public import TNLean.MPS.CanonicalForm.Periodic.CyclicWordSpan
public import TNLean.MPS.Tensor.GroundSpace.IntersectionProperty
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.CanonicalForm.Periodic.CyclicBlockedWordSpan
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.CyclicBoundaryIntersection
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicPrimitiveGroundSpace
import TNLean.MPS.Transfer.Primitivity.Definitions

/-!
# One-step intersection of the open ground spaces of a periodic tensor

The cyclic primitive sector resolution supplies a simultaneous blocked word
span. Its embedded corner algebra is one cyclic matrix degree of the original
tensor. Left-canonical normalization propagates that span to every later
original length, and restricted boundary injectivity gives the one-step
intersection. No divisibility condition on the original interval length is
imposed.

**Scope restriction (periodic tensor presentation):** The statements concern
an explicitly supplied normalized periodic tensor. The passage from a general
GVBS presentation to such tensors is described in
docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.

Source: Nachtergaele, arXiv:cond-mat/9410110, equations (3.10)--(3.11) and
Section 6, lines 2649--2675; arXiv:1708.00029, Lemma bdcf, for the cyclic
sector resolution.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] {D m : ℕ}

/-- Periodicity gives a cyclic projection resolution whose every sufficiently
large matrix degree is spanned by words of that original length.
Source: arXiv:1708.00029, Lemma bdcf; Nachtergaele,
arXiv:cond-mat/9410110, Section 6 and equations (3.10)--(3.11). -/
theorem IsPeriodic.exists_eventually_cyclic_wordSpan
    {A : MPTensor α (Fin D)} (hA : IsPeriodic m A) :
    let _ : NeZero m := ⟨Nat.ne_of_gt hA.period_pos⟩
    ∃ P : ZMod m → Matrix (Fin D) (Fin D) ℂ,
      (∀ u, (P u).IsHermitian) ∧
      (∀ u v, P u * P v = if u = v then P u else 0) ∧
      (∑ u, P u) = 1 ∧
      (∀ u i, P u * A i = A i * P (u + 1)) ∧
      ∃ n₀, ∀ n ≥ n₀, Kraus.wordSpan A n = cyclicMatrixSubspace P n := by
  classical
  let : NeZero m := ⟨Nat.ne_of_gt hA.period_pos⟩
  obtain ⟨dim, hdim, B, Q, V, ρ, hP, hρ, hDistinct, hproj, hsum, hshift,
    hiso, hV, hInt, hCoInt⟩ := hA.exists_cyclic_primitive_sector_resolution
  let : ∀ j, NeZero (dim j) := fun j => ⟨Nat.ne_of_gt (hdim j)⟩
  let e : ZMod m ≃ Fin m := (ZMod.finEquiv m).symm.toEquiv
  let P : ZMod m → Matrix (Fin D) (Fin D) ℂ := fun u => Q (e (-u))
  have hHerm : ∀ u, (P u).IsHermitian := fun u => (hproj (e (-u))).1
  have hOrth : ∀ u v, P u * P v = if u = v then P u else 0 := by
    intro u v
    simpa only [P, Equiv.apply_eq_iff_eq, neg_inj] using
      orthogonalProjection_mul_eq_ite_of_sum_eq_one Q hproj hsum (e (-u)) (e (-v))
  have hSum : ∑ u, P u = 1 :=
    ((Equiv.neg (ZMod m)).trans e).sum_comp Q |>.trans hsum
  have heAdd (u : ZMod m) : e (u + 1) = e u + 1 := by
    change (ZMod.finEquiv m).symm (u + 1) = (ZMod.finEquiv m).symm u + 1
    rw [map_add, map_one]
  have hCycle : ∀ u i, P u * A i = A i * P (u + 1) := by
    intro u i
    have h := hshift (e (-(u + 1))) i
    rw [← heAdd] at h
    simpa only [P, neg_add, neg_neg, neg_add_cancel_right] using h
  have hVP : ∀ j, ∃ u : ZMod m, V j * (V j)ᴴ = P u := by
    intro j
    refine ⟨-(ZMod.finEquiv m j), ?_⟩
    change V j * (V j)ᴴ = Q ((ZMod.finEquiv m).symm (- -(ZMod.finEquiv m j)))
    rw [neg_neg, RingEquiv.symm_apply_apply, hV]
  obtain ⟨q, _, hq⟩ := exists_positive_wordTupleSpanTop_of_isNormal
    (fun j ↦ isNormal_of_hasComplementaryFixedPointGap_with_posDef (hP j) (hρ j)) hdim hDistinct
  have hSumV : ∑ j, V j * (V j)ᴴ = 1 := by simpa only [hV] using hsum
  have hSpan := wordSpan_eq_cyclicMatrixSubspace_of_blocked_sector_span
    A P B V hiso hSumV hInt hVP hCycle hq
  exact ⟨P, hHerm, hOrth, hSum, hCycle, q * m, fun n hn =>
    wordSpan_eq_cyclicMatrixSubspace_of_ge A P hHerm hCycle hA.leftCanonical hSpan hn⟩

/-- The original boundary spaces of a periodic tensor satisfy the one-step
intersection at all sufficiently large lengths, without a residue restriction.
Source: Nachtergaele, arXiv:cond-mat/9410110, equations (3.10)--(3.11). -/
theorem IsPeriodic.exists_eventually_groundSpace_restriction_intersection
    {A : MPTensor α (Fin D)} (hA : IsPeriodic m A) :
    ∃ n₀, ∀ n ≥ n₀,
      ((⨅ b : α, (groundSpace A (n + 1)).comap (restrictLastₗ b)) ⊓
        ⨅ a : α, (groundSpace A (n + 1)).comap (restrictFirstₗ a)) =
        groundSpace A (n + 2) := by
  classical
  let : NeZero m := ⟨Nat.ne_of_gt hA.period_pos⟩
  obtain ⟨P, hP, hOrth, hSum, hCycle, n₀, hSpan⟩ := hA.exists_eventually_cyclic_wordSpan
  exact ⟨n₀, fun n hn => groundSpace_eq_restriction_intersection_of_cyclic_wordSpan
    A P hP hOrth hSum hCycle hA.leftCanonical (hSpan n hn)⟩

end MPSTensor
