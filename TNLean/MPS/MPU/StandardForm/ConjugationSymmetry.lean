/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardFormCircuit
public import QICLean.Analysis.Isometry.UnitaryEntrywiseConjugation
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGates
import TNLean.MPS.CanonicalForm.NormalBlocks.Conjugation

/-!
# Conjugation equations of a supplied two-site standard form

The literal gate equation `conj(u) = (x ⊗ y) u` implies the Kronecker identity
needed for the common symmetric or skew-symmetric case. Both literal gate
equations imply that every positive-length periodic operator of the supplied
two-site standard form is fixed by entrywise complex conjugation: conjugate
the two circuit layers, then cancel each internal unitary against its adjoint.

These are the algebraic and contraction steps in arXiv:1703.09188, Proposition
`prop1conj`, lines 1006–1039. Existence of the local gauges from global
conjugation invariance is not assumed or asserted here.

**Scope restriction (blocked rings):** The periodic result concerns the
supplied blocked tensor; for a standard form of `U.blockOp 2`, it therefore
concerns even lengths of the original tensor `U`. See
`docs/paper-gaps/mpu_standard_form_parity_gap.tex` for the unblocked reading.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r N : ℕ}

/-- Entrywise conjugation of an MPO tensor, without a physical or virtual
index swap. Source: arXiv:1703.09188, `prop1conj`, lines 1008–1010. -/
def mapStar (W : MPTensor (α × α) (Fin D)) : MPTensor (α × α) (Fin D) :=
  fun ij ↦ (W ij).map (starRingEnd ℂ)

omit [Fintype α] [DecidableEq α] in
/-- Conjugating every coefficient conjugates the periodic operator at each
length, including zero. This is the finite-chain meaning of conjugation in
arXiv:1703.09188, `paper_v2.tex` lines 1008–1010. -/
theorem mpo_map_star (W : MPTensor (α × α) (Fin D)) (N : ℕ) :
    mpo (mapStar W) N =
      (mpo W N).map (starRingEnd ℂ) := by
  ext σ τ
  change Matrix.trace (evalWord _ (List.ofFn σ) (List.ofFn τ)) =
    starRingEnd ℂ (Matrix.trace (evalWord W (List.ofFn σ) (List.ofFn τ)))
  rw [evalWord_ofFn, evalWord_ofFn, AddMonoidHom.map_trace]
  congr 1
  simpa only [List.map_ofFn, Function.comp_def, RingHom.mapMatrix_apply,
    MPOTensor.mapStar] using
    (map_list_prod (starRingEnd ℂ).mapMatrix
      (List.ofFn fun i : Fin N ↦ W (σ i, τ i))).symm

omit [Fintype α] [DecidableEq α] in
/-- Operator blocking commutes with entrywise complex conjugation at every length `L`.
Source: arXiv:1703.09188, `blocking`, lines 297--305, and `prop1conj`, lines 1008--1012. -/
theorem mapStar_blockOp (U : MPTensor (α × α) (Fin D)) (L : ℕ) :
    MPOTensor.mapStar (U.blockOp L) = (MPOTensor.mapStar U).blockOp L := by
  funext ⟨σ, τ⟩
  exact (MPSTensor.evalWord_mapStar U (List.ofFn fun k ↦ (σ k, τ k))).symm

/-- Conjugating every coefficient transports the actual supplied standard
form to the conjugate tensor, with gates exactly `conj(u), conj(v)`.
This is the comparison standard form used in arXiv:1703.09188, proof of
`prop1conj`, lines 1030–1033; no new choice of gates is made. -/
def TwoSiteStandardFormData.mapStar
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) :
    TwoSiteStandardFormData (MPOTensor.mapStar W)
      (u.map (starRingEnd ℂ)) (v.map (starRingEnd ℂ)) := by
  refine {
    phys_nonempty := S.phys_nonempty
    bond_pos := S.bond_pos
    left_pos := S.left_pos
    right_pos := S.right_pos
    X₁ := S.X₁.map (starRingEnd ℂ)
    X₂ := S.X₂.map (starRingEnd ℂ)
    u_unitary := Matrix.IsUnitaryBetween.map_star (A := u) S.u_unitary
    v_unitary := Matrix.IsUnitaryBetween.map_star (A := v) S.v_unitary
    v_apply := ?_
    W_apply := ?_
  }
  · intro i₁ i₂ s t
    simpa only [Matrix.map_apply, map_sum, map_mul] using
      congrArg (starRingEnd ℂ) (S.v_apply i₁ i₂ s t)
  · intro i j a c
    simpa only [MPOTensor.mapStar, Matrix.map_apply, map_sum, map_mul] using
      congrArg (starRingEnd ℂ) (S.W_apply i j a c)

omit [Fintype α] [DecidableEq α] in
/-- Entrywise conjugation of the unshifted layer conjugates its supplied
gate, in arXiv:1703.09188, equation `uconjugation`, lines 1021–1022. -/
theorem twoSiteUnshiftedLayer_map_star
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) :
    (twoSiteUnshiftedLayer (N := N) u).map (starRingEnd ℂ) =
      twoSiteUnshiftedLayer (N := N) (u.map (starRingEnd ℂ)) := by
  ext i j
  simp [twoSiteUnshiftedLayer, Matrix.map_apply, map_prod]

omit [Fintype α] [DecidableEq α] in
/-- Entrywise conjugation of the shifted layer conjugates its supplied gate,
in arXiv:1703.09188, equation `vconjugation`, lines 1023–1025. -/
theorem twoSiteShiftedLayer_map_star [NeZero N]
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) :
    (twoSiteShiftedLayer (N := N) v).map (starRingEnd ℂ) =
      twoSiteShiftedLayer (N := N) (v.map (starRingEnd ℂ)) := by
  ext i j
  simp [twoSiteShiftedLayer, Matrix.map_apply, map_prod]

/-- Contracting the two literal conjugation equations makes every periodic
operator of the supplied two-site standard form invariant under entrywise
conjugation. This is the direct circuit-contraction argument in
arXiv:1703.09188, Proposition `prop1conj`, lines 1029–1030, on positive
blocked rings. No generic MPS symmetry theorem is used. -/
theorem TwoSiteStandardFormData.map_star_mpo_eq_of_gate_conjugation [NeZero N]
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (x : Matrix.unitaryGroup (Fin ℓ) ℂ) (y : Matrix.unitaryGroup (Fin r) ℂ)
    (hu : u.map (starRingEnd ℂ) =
      ((x : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ (y : Matrix (Fin r) (Fin r) ℂ)) * u)
    (hv : v.map (starRingEnd ℂ) = v *
      (star (y : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ star (x : Matrix (Fin ℓ) (Fin ℓ) ℂ))) :
    (mpo W N).map (starRingEnd ℂ) = mpo W N := by
  let e := (twoSitePairConfigEquiv α N).symm
  apply (Matrix.reindex e e).injective
  have hcircuit := TwoSiteStandardFormData.mpo_eq_shifted_mul_unshifted (N := N) W u v S
  change (Matrix.reindex e e (mpo W N)).map (starRingEnd ℂ) =
    Matrix.reindex e e (mpo W N)
  rw [hcircuit, Matrix.map_mul, twoSiteShiftedLayer_map_star,
    twoSiteUnshiftedLayer_map_star, hu, hv, twoSiteCircuit_eq_of_gate_gauges]

end MPOTensor
