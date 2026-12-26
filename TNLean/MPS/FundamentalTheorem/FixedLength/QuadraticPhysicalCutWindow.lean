/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.FixedLength.InjectivePeriodicCuts
public import TNLean.MPS.Tensor.VaryingBond.MinimalCutRepresentation
public import TNLean.MPS.FundamentalTheorem.FixedLength.QuadraticReconstruction

/-!
# The gauges of the actual physical cut window

Fix any bases of the physical cut column spaces of the state of an
injective tensor along an interior window. The local matrices are the
physical slicing maps in those bases. Changing to the derived virtual cut
bases turns every local matrix into the doubled tensor `A_i ⊗ 1` and
constructs the row and column unknowns of system (S); their inverse
relations follow from composition of identity maps. No window gauge or rank
equality is supplied. The normalized solution of (S) follows in
`QuadraticPerronNormalization`.

Source: PGVWC07, arXiv:quant-ph/0608197, first clause of Theorem 8,
MPSarchive.tex lines 1139--1169.
-/

@[expose] public section

open ManyBody (interval cutMatrix cutRank RegionConfig ComplConfig)

open MPTensor

open Matrix MPSPreparation
open scoped BigOperators Kronecker

namespace MPSTensor

variable {d D N L m : ℕ}

/-- The actual OBC window obtained by expressing physical-coordinate
slicing in the chosen physical cut bases. The dimensions of these bases
are justified by the C1 cut-rank theorem when they are selected.
Source: PGVWC07, MPSarchive.tex lines 1139--1152. -/
noncomputable def quadraticPhysicalCutWindow (ψ : (Fin N → Fin d) → ℂ)
    (C : (j : Fin (m + 1)) →
      Module.Basis (Fin D × Fin D) ℂ (cutColumnSpace ψ (L + j.val))) :
    Fin m → Fin d → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  fun j i ↦ LinearMap.toMatrix (C j.succ) (C j.castSucc) (cutSlice ψ (L + j.val) i)

/-- Actual physical cut bases determine invertible change-of-basis matrices
`P k` at every cut of the window, endpoints included, in which the window
matrices are the doubled tensor: `P_j H_j^i P_{j+1}⁻¹ = A_i ⊗ 1`. These are
the matrices of the endpoint-invertibility argument recorded in
`docs/paper-gaps/pgvwc07_quadratic_reconstruction_phase.tex`.
Source: PGVWC07, MPSarchive.tex lines 1080--1086 and 1139--1152. -/
theorem exists_physicalCutWindow_invertible_gauges {A : MPSTensor d D}
    (hcut : ∀ j : Fin (m + 1), L + j.val ≤ N)
    (hleft : ∀ j : Fin (m + 1), Kraus.IsNBlkInjective A (L + j.val))
    (hright : ∀ j : Fin (m + 1), Kraus.IsNBlkInjective A (N - (L + j.val)))
    (C : (j : Fin (m + 1)) → Module.Basis (Fin D × Fin D) ℂ
      (cutColumnSpace (mpv A (N := N)) (L + j.val))) :
    ∃ P P' : Fin (m + 1) → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
      (∀ k, P k * P' k = 1) ∧
      ∀ (j : Fin m) (i : Fin d),
        P j.castSucc * quadraticPhysicalCutWindow (mpv A) C j i * P' j.succ =
          A i ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) := by
  classical
  let Q (j : Fin (m + 1)) := periodicCutBasis (hcut j) (hleft j) (hright j)
  let P (k : Fin (m + 1)) := LinearMap.toMatrix (C k) (Q k) LinearMap.id
  let P' (k : Fin (m + 1)) := LinearMap.toMatrix (Q k) (C k) LinearMap.id
  have hinverse (k : Fin (m + 1)) : P k * P' k = 1 := by
    change LinearMap.toMatrix (C k) (Q k) LinearMap.id *
      LinearMap.toMatrix (Q k) (C k) LinearMap.id = 1
    rw [← LinearMap.toMatrix_comp (Q k) (C k) (Q k)]
    simp only [LinearMap.id_comp, LinearMap.toMatrix_id]
  have hlocal (j : Fin m) (i : Fin d) :
      P j.castSucc * quadraticPhysicalCutWindow (mpv A) C j i * P' j.succ =
        A i ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) := by
    change (LinearMap.toMatrix (C j.castSucc) (Q j.castSucc) LinearMap.id *
      LinearMap.toMatrix (C j.succ) (C j.castSucc) (cutSlice (mpv A) (L + j.val) i)) *
      LinearMap.toMatrix (Q j.succ) (C j.succ) LinearMap.id = _
    rw [← LinearMap.toMatrix_comp (C j.succ) (C j.castSucc) (Q j.castSucc),
      ← LinearMap.toMatrix_comp (Q j.succ) (C j.succ) (Q j.castSucc)]
    simp only [LinearMap.id_comp, LinearMap.comp_id]
    exact toMatrix_cutSlice_periodicCutBasis (hcut j.succ)
      (hleft j.castSucc) (hright j.castSucc) (hleft j.succ) (hright j.succ) i
  exact ⟨P, P', hinverse, hlocal⟩

/-- Actual physical cut bases determine both comparison gauges before
any tensor normalization is imposed. Their equations follow from changes
of basis and the original physical slicing maps.
Source: PGVWC07, MPSarchive.tex lines 1080--1086 and 1139--1152. -/
theorem exists_physicalCutWindow_gauges {A : MPSTensor d D}
    (hcut : ∀ j : Fin (m + 1), L + j.val ≤ N)
    (hleft : ∀ j : Fin (m + 1), Kraus.IsNBlkInjective A (L + j.val))
    (hright : ∀ j : Fin (m + 1), Kraus.IsNBlkInjective A (N - (L + j.val)))
    (C : (j : Fin (m + 1)) → Module.Basis (Fin D × Fin D) ℂ
      (cutColumnSpace (mpv A (N := N)) (L + j.val))) :
    ∃ Y Z : Fin m → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
      (∀ (j : Fin m) (i : Fin d), Y j * quadraticPhysicalCutWindow (mpv A) C j i * Z j =
        A i ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) ∧
      ∀ (j : Fin m) (hj : j.val + 1 < m), Y ⟨j.val + 1, hj⟩ * Z j = 1 := by
  obtain ⟨P, P', hinverse, hlocal⟩ :=
    exists_physicalCutWindow_invertible_gauges hcut hleft hright C
  exact ⟨fun j ↦ P j.castSucc, fun j ↦ P' j.succ, hlocal, fun j _ ↦ hinverse j.succ⟩

end MPSTensor
