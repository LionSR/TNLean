/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.FixedPoint.MeanErgodic.LimitingGramMetric
import TNLean.MPS.ParentHamiltonian.BoundaryMap.SpectatorBoundaryGram

/-!
# Mixed Gram of overlapping spectator boundary maps

This file computes the mixed Gram between the tail and left spectator boundary
maps in the common ambient spaces used by Nachtergaele's martingale conditions
C3 and C3'. The calculation is exact: after fixing the prefix spectator \(u\)
and the arbitrary-increment spectator \(j\), the overlap is the length-\(l\) MPS
Gram pairing of the two virtual matrices obtained at the ends of the overlap.

The identities below are reconstructed directly from the boundary-map definitions,
word factorization, and trace cyclicity. They are not stated in this form by FNW
or Nachtergaele. The sourced targets are the projector defects in Nachtergaele,
arXiv:cond-mat/9410110, equations (2.4)--(2.5); the rational numerical estimate is
quoted after equation (2.4) and in Section 6, equation (6.1). No numerical estimate
is asserted here.

## Main results

* `inner_tailBoundaryMapES_adjoint_leftBoundaryMapES_q`
* `inner_tailBoundaryMapES_adjoint_leftBoundaryMapES`
* `inner_tailBoundaryMapES_adjoint_leftBoundaryMapES_centered`
* `inner_reassocTailBoundaryMapES_adjoint_leftBoundaryMapES`
* `inner_reassocTailBoundaryMapES_adjoint_leftBoundaryMapES_centered`
-/

open scoped Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

open scoped Matrix.Norms.Frobenius

/-- Three consecutive configuration blocks are equivalent to a configuration on
their concatenated chain. -/
private def cfgAppendThreeEquiv (K l R : ℕ) :
    (Fin K → α) × ((Fin l → α) × (Fin R → α)) ≃ (Fin (K + (l + R)) → α) :=
  (Equiv.prodCongr (Equiv.refl (Fin K → α)) (Fin.appendEquiv l R)).trans
    (Fin.appendEquiv K (l + R))

omit [DecidableEq α] [Fintype α] in
@[simp]
private theorem cfgAppendThreeEquiv_apply (K l R : ℕ)
    (u : (Fin K → α)) (τ : (Fin l → α)) (j : (Fin R → α)) :
    cfgAppendThreeEquiv K l R (u, (τ, j)) = Fin.append u (Fin.append τ j) := rfl

omit [DecidableEq α] in
/-- Exact arbitrary-increment mixed-Gram identity for the overlapping windows in
Nachtergaele's C3' geometry (arXiv:cond-mat/9410110, equation (2.5)).

For a prefix spectator \(u\) and a \(q\)-site increment spectator \(j\), the tail
boundary matrix entering the \(l\)-site overlap is \(A^j X_u\), while the left
boundary matrix is \(Z_j A^u\). Thus the mixed Gram is a sum of length-\(l\)
ground-space Gram pairings with exactly this multiplication order. The canonical
reindexing only identifies \(K+(l+q)\) with \((K+l)+q\).

This is an algebraic identity reconstructed from the definitions. It is not the
analytic C3' norm estimate in equation (2.5), and it asserts no contraction or
uniformity in the increment. -/
theorem inner_tailBoundaryMapES_adjoint_leftBoundaryMapES_q
    (A : MPTensor α (Fin D)) (K l q : ℕ)
    (x : BoundaryFamilySpace (D := D) (Fin K → α))
    (y : BoundaryFamilySpace (D := D) (Fin q → α)) :
    inner ℂ x ((tailBoundaryMapES A K (l + q)).adjoint
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.arrowCongr (finCongr (Nat.add_assoc K l q)) (Equiv.refl α)))
        (leftBoundaryMapES A (K + l) q y))) =
      ∑ u : (Fin K → α), ∑ j : (Fin q → α),
        inner ℂ
          (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
            (Kraus.evalWord A (List.ofFn j) *
              boundaryFamilyEquiv (D := D) (Fin K → α) x u))
          (groundSpaceGram A l
            (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
              (boundaryFamilyEquiv (D := D) (Fin q → α) y j *
                Kraus.evalWord A (List.ofFn u)))) := by
  classical
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
  trans ∑ p : (Fin K → α) × ((Fin l → α) × (Fin q → α)),
      inner ℂ
        ((tailBoundaryMapES A K (l + q) x) (cfgAppendThreeEquiv K l q p))
        ((leftBoundaryMapES A (K + l) q y)
          ((Equiv.arrowCongr (finCongr (Nat.add_assoc K l q))
            (Equiv.refl α)).symm (cfgAppendThreeEquiv K l q p)))
  · symm
    apply Fintype.sum_equiv (cfgAppendThreeEquiv K l q)
    intro p
    rfl
  · simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [groundSpaceGram, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right,
      groundSpaceMapES_frobeniusEquivEuclidean_apply,
      groundSpaceMapES_frobeniusEquivEuclidean_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro τ _
    have hTailPrefix :
        Fin.append u (Fin.append τ j) ∘ Fin.castAdd (l + q) = u := by
      ext i
      simp [Fin.append_left]
    have hTailSuffix :
        Fin.append u (Fin.append τ j) ∘ Fin.natAdd K = Fin.append τ j := by
      ext i
      simp [Fin.append_right]
    have hAssoc :
        (Equiv.arrowCongr (finCongr (Nat.add_assoc K l q))
          (Equiv.refl α)).symm (Fin.append u (Fin.append τ j)) =
            Fin.append (Fin.append u τ) j := by
      rw [Equiv.arrowCongr_symm]
      ext i
      rw [Equiv.arrowCongr_apply]
      simp only [Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply,
        finCongr_symm, finCongr_apply]
      exact congrFun (Fin.append_assoc u τ j).symm i
    have hLeftPrefix :
        (Equiv.arrowCongr (finCongr (Nat.add_assoc K l q))
            (Equiv.refl α)).symm (Fin.append u (Fin.append τ j)) ∘
              Fin.castAdd q = Fin.append u τ := by
      rw [hAssoc]
      ext i
      simp [Fin.append_left]
    have hLeftSuffix :
        (Equiv.arrowCongr (finCongr (Nat.add_assoc K l q))
            (Equiv.refl α)).symm (Fin.append u (Fin.append τ j)) ∘
              Fin.natAdd (K + l) = j := by
      rw [hAssoc]
      ext i
      simp [Fin.append_right]
    have hTailTrace :
        Matrix.trace
            (Kraus.evalWord A (List.ofFn (Fin.append τ j)) *
              boundaryFamilyEquiv (D := D) (Fin K → α) x u) =
          Matrix.trace
            (Kraus.evalWord A (List.ofFn τ) *
              (Kraus.evalWord A (List.ofFn j) *
                boundaryFamilyEquiv (D := D) (Fin K → α) x u)) := by
      rw [List.ofFn_fin_append, Kraus.evalWord_append]
      simp only [Matrix.mul_assoc]
    have hLeftTrace :
        Matrix.trace
            (Kraus.evalWord A (List.ofFn (Fin.append u τ)) *
              boundaryFamilyEquiv (D := D) (Fin q → α) y j) =
          Matrix.trace
            (Kraus.evalWord A (List.ofFn τ) *
              (boundaryFamilyEquiv (D := D) (Fin q → α) y j *
                Kraus.evalWord A (List.ofFn u))) := by
      rw [List.ofFn_fin_append, Kraus.evalWord_append]
      symm
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle
        (Kraus.evalWord A (List.ofFn τ))
        (boundaryFamilyEquiv (D := D) (Fin q → α) y j)
        (Kraus.evalWord A (List.ofFn u))
    simp only [tailBoundaryMapES_apply, WithLp.linearEquiv_symm_apply,
      AddEquiv.toEquiv_eq_coe, Equiv.invFun_as_coe, AddEquiv.coe_toEquiv_symm,
      WithLp.addEquiv_symm_apply, cfgAppendThreeEquiv_apply,
      tailBoundaryMap_apply, boundaryFamilyEquiv_apply_apply,
      leftBoundaryMapES_apply, leftBoundaryMap_apply, RCLike.inner_apply,
      groundSpaceMap_apply, hTailPrefix, hTailSuffix, hLeftPrefix, hLeftSuffix]
    simp only [boundaryFamilyEquiv_apply_apply] at hTailTrace hLeftTrace
    rw [hLeftTrace]
    rw [hTailTrace]

omit [DecidableEq α] in
/-- Exact mixed-Gram identity for the overlapping windows in Nachtergaele's C3
geometry (arXiv:cond-mat/9410110, equation (2.4)).

For a prefix spectator \(u\) and a one-site spectator \(j\), the tail boundary
matrix entering the \(l\)-site overlap is \(A^j X_u\), while the left boundary
matrix is \(Z_j A^u\). Thus the mixed Gram is a sum of length-\(l\) ground-space
Gram pairings with exactly this multiplication order.

This is an algebraic identity reconstructed from the definitions, not the FNW
contraction estimate quoted by Nachtergaele after equation (2.4) and in equation
(6.1). -/
theorem inner_tailBoundaryMapES_adjoint_leftBoundaryMapES
    (A : MPTensor α (Fin D)) (K l : ℕ)
    (x : BoundaryFamilySpace (D := D) (Fin K → α))
    (y : BoundaryFamilySpace (D := D) (Fin 1 → α)) :
    inner ℂ x ((tailBoundaryMapES A K (l + 1)).adjoint
      (leftBoundaryMapES A (K + l) 1 y)) =
      ∑ u : (Fin K → α), ∑ j : (Fin 1 → α),
        inner ℂ
          (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
            (Kraus.evalWord A (List.ofFn j) *
              boundaryFamilyEquiv (D := D) (Fin K → α) x u))
          (groundSpaceGram A l
            (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
              (boundaryFamilyEquiv (D := D) (Fin 1 → α) y j *
                Kraus.evalWord A (List.ofFn u)))) := by
  classical
  convert inner_tailBoundaryMapES_adjoint_leftBoundaryMapES_q A K l 1 x y using 1
  apply congrArg (fun z => inner ℂ x ((tailBoundaryMapES A K (l + 1)).adjoint z))
  apply PiLp.ext
  intro σ
  rfl

omit [DecidableEq α] in
/-- The canonical arbitrary-increment mixed Gram expressed through the named
reassociated tail boundary map.  This is the same operator as
`inner_tailBoundaryMapES_adjoint_leftBoundaryMapES_q`; the only difference is that
`reassocTailBoundaryMapES` carries out the canonical physical reassociation. -/
theorem inner_reassocTailBoundaryMapES_adjoint_leftBoundaryMapES
    (A : MPTensor α (Fin D)) (K L Q : ℕ)
    (x : BoundaryFamilySpace (D := D) (Fin K → α))
    (y : BoundaryFamilySpace (D := D) (Fin Q → α)) :
    inner ℂ x ((reassocTailBoundaryMapES A K L Q).adjoint
      (leftBoundaryMapES A (K + L) Q y)) =
      ∑ u : (Fin K → α), ∑ j : (Fin Q → α),
        inner ℂ
          (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
            (Kraus.evalWord A (List.ofFn j) *
              boundaryFamilyEquiv (D := D) (Fin K → α) x u))
          (groundSpaceGram A L
            (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
              (boundaryFamilyEquiv (D := D) (Fin Q → α) y j *
                Kraus.evalWord A (List.ofFn u)))) := by
  classical
  rw [reassocTailBoundaryMapES, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply]
  rw [show (physicalReassocES (α := α) K L Q).toContinuousLinearMap.adjoint =
      (physicalReassocES (α := α) K L Q).symm.toContinuousLinearMap from
    LinearIsometryEquiv.adjoint_eq_symm _]
  exact inner_tailBoundaryMapES_adjoint_leftBoundaryMapES_q A K L Q x y

omit [DecidableEq α] in
/-- Centered form of the arbitrary-increment mixed Gram, written with the named
reassociated tail boundary map. -/
theorem inner_reassocTailBoundaryMapES_adjoint_leftBoundaryMapES_centered
    (A : MPTensor α (Fin D)) (K L Q : ℕ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (htr : Matrix.trace ρ ≠ 0)
    (x : BoundaryFamilySpace (D := D) (Fin K → α))
    (y : BoundaryFamilySpace (D := D) (Fin Q → α)) :
    inner ℂ x ((reassocTailBoundaryMapES A K L Q).adjoint
        (leftBoundaryMapES A (K + L) Q y)) -
      ∑ u : (Fin K → α), ∑ j : (Fin Q → α),
        inner ℂ
          (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
            (Kraus.evalWord A (List.ofFn j) *
              boundaryFamilyEquiv (D := D) (Fin K → α) x u))
          (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
            ((Matrix.trace ρ)⁻¹ •
              ((boundaryFamilyEquiv (D := D) (Fin Q → α) y j *
                Kraus.evalWord A (List.ofFn u)) * ρ))) =
      ∑ u : (Fin K → α), ∑ j : (Fin Q → α),
        inner ℂ
          (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
            (Kraus.evalWord A (List.ofFn j) *
              boundaryFamilyEquiv (D := D) (Fin K → α) x u))
          ((groundSpaceGram A L -
              Matrix.gramReshuffle (fixedPointProj ρ htr))
            (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
              (boundaryFamilyEquiv (D := D) (Fin Q → α) y j *
                Kraus.evalWord A (List.ofFn u)))) := by
  classical
  rw [inner_reassocTailBoundaryMapES_adjoint_leftBoundaryMapES]
  simp_rw [sub_apply, inner_sub_right,
    Matrix.gramReshuffle_fixedPointProj_frobeniusEquivEuclidean_apply,
    Finset.sum_sub_distrib]

omit [DecidableEq α] in
/-- Exact centering of the overlapping mixed Gram at the nonidentity limiting
Gram metric.

The limiting term acts by right multiplication: on the fiber indexed by
\((u,j)\), it sends \(Y_jA^u\) to
\((\operatorname{tr}\rho)^{-1}Y_jA^u\rho\). Hence subtracting this term leaves
exactly the same mixed pairing with the finite Gram operator minus its limiting
metric.

This identity is reconstructed algebraically from the mixed-Gram formula and
the limiting-metric computation. It is not attributed to FNW or Nachtergaele,
and it asserts no convergence or norm estimate. -/
theorem inner_tailBoundaryMapES_adjoint_leftBoundaryMapES_centered
    (A : MPTensor α (Fin D)) (K l : ℕ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (htr : Matrix.trace ρ ≠ 0)
    (x : BoundaryFamilySpace (D := D) (Fin K → α))
    (y : BoundaryFamilySpace (D := D) (Fin 1 → α)) :
    inner ℂ x ((tailBoundaryMapES A K (l + 1)).adjoint
        (leftBoundaryMapES A (K + l) 1 y)) -
      ∑ u : (Fin K → α), ∑ j : (Fin 1 → α),
        inner ℂ
          (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
            (Kraus.evalWord A (List.ofFn j) *
              boundaryFamilyEquiv (D := D) (Fin K → α) x u))
          (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
            ((Matrix.trace ρ)⁻¹ •
              ((boundaryFamilyEquiv (D := D) (Fin 1 → α) y j *
                Kraus.evalWord A (List.ofFn u)) * ρ))) =
      ∑ u : (Fin K → α), ∑ j : (Fin 1 → α),
        inner ℂ
          (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
            (Kraus.evalWord A (List.ofFn j) *
              boundaryFamilyEquiv (D := D) (Fin K → α) x u))
          ((groundSpaceGram A l -
              Matrix.gramReshuffle (fixedPointProj ρ htr))
            (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
              (boundaryFamilyEquiv (D := D) (Fin 1 → α) y j *
                Kraus.evalWord A (List.ofFn u)))) := by
  classical
  rw [inner_tailBoundaryMapES_adjoint_leftBoundaryMapES]
  simp_rw [sub_apply, inner_sub_right,
    Matrix.gramReshuffle_fixedPointProj_frobeniusEquivEuclidean_apply,
    Finset.sum_sub_distrib]

end MPSTensor
