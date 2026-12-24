/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.TwoProjectionCompression
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import TNLean.MPS.Tensor.GroundSpace.SuffixWindow

/-!
# Open-chain ground-projector geometry

This file defines the two open-chain ground spaces in Nachtergaele's
martingale condition C3 and the martingale difference. The defect estimate is proved in
`ProjectorDefect`, and the passage from open chains to rings in `Gap/Comparison`; see
`docs/paper-gaps/cpgsv21_martingale_overlap.tex`.

For the increasing intervals \(\Lambda_n = [1, n]\) in arXiv:cond-mat/9410110,
eq. (2.4), the two spaces are the ground conditions on \(\Lambda_n\) and on the tail
\(\Lambda_{n+1} \setminus \Lambda_{n-l}\) inside the common ambient chain
\(\Lambda_{n+1}\).

## Main results

* `MPSTensor.openChainLeftGroundSpaceES` — the left-window ground space.
* `MPSTensor.openChainTailGroundSpaceES` — the tail-window ground space.
* `MPSTensor.openChainMartingaleDifferenceES` — Nachtergaele's martingale difference.
* `MPSTensor.openChainTailGroundProjection_comp_martingaleDifference` — composed with the tail
  projection, the martingale difference is the projector defect.

## References

* B. Nachtergaele, arXiv:cond-mat/9410110, eqs. (2.4)--(2.5), Theorem 3,
  and Section 6.
-/

@[expose] public section

open scoped InnerProductSpace

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}


/-- The open-chain left-window ground subspace on \(L + 1\) sites.

Membership says that every restriction obtained by fixing the final site lies
in \(G_L(A)\). This is the Hilbert-space range of the projector
\(G_{\Lambda_n}\) acting in the ambient space for \(\Lambda_{n+1}\) in Nachtergaele,
arXiv:cond-mat/9410110, eq. (2.4). -/
noncomputable def openChainLeftGroundSpaceES (A : MPTensor α (Fin D)) (L : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin (L + 1) → α)) :=
  (⨅ j : α, (groundSpace A L).comap (restrictLastₗ j)).map
    (WithLp.linearEquiv 2 ℂ (NSiteSpace α (L + 1))).symm.toLinearMap

/-- The open-chain tail-window ground subspace on \(K + L\) sites.

Membership says that every restriction obtained by fixing the \(K\)-site prefix
lies in \(G_L(A)\). For \(L = l + 1\), this is the Hilbert-space range of
\(G_{\Lambda_{n+1} \setminus \Lambda_{n-l}}\) in Nachtergaele,
arXiv:cond-mat/9410110, eq. (2.4). -/
noncomputable def openChainTailGroundSpaceES (A : MPTensor α (Fin D)) (K L : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin (K + L) → α)) :=
  (⨅ u : Fin K → α, (groundSpace A L).comap (tailRestrictₗ u)).map
    (WithLp.linearEquiv 2 ℂ (NSiteSpace α (K + L))).symm.toLinearMap

/-- The orthogonal projector onto the open-chain left-window ground subspace. -/
noncomputable def openChainLeftGroundProjectionES (A : MPTensor α (Fin D)) (L : ℕ) :
    EuclideanSpace ℂ (Fin (L + 1) → α) →L[ℂ] EuclideanSpace ℂ (Fin (L + 1) → α) :=
  (openChainLeftGroundSpaceES A L).starProjection

/-- The orthogonal projector onto the open-chain tail-window ground subspace. -/
noncomputable def openChainTailGroundProjectionES (A : MPTensor α (Fin D)) (K L : ℕ) :
    EuclideanSpace ℂ (Fin (K + L) → α) →L[ℂ] EuclideanSpace ℂ (Fin (K + L) → α) :=
  (openChainTailGroundSpaceES A K L).starProjection

/-- Nachtergaele's physical open-chain martingale difference
\(E_n=G_{\Lambda_n}-G_{\Lambda_{n+1}}\), represented in the Hilbert space on
\(\Lambda_{n+1}\), for the MPS parent interaction of length \(l+1\).

The indices are \(n=K+l\) and \(n_l=l+1\). Block injectivity identifies the MPS
ground spaces below with the corresponding open-parent Hamiltonian kernels,
and \(0<K\) excludes the undersized volume with no nonwrapping window. See
arXiv:cond-mat/9410110, equation `(En)` and the identity following condition C3
in equation (2.4). -/
noncomputable def openChainMartingaleDifferenceES [NeZero D]
    (A : MPTensor α (Fin D)) (K l : ℕ) :
    EuclideanSpace ℂ (Fin (K + l + 1) → α) →L[ℂ]
      EuclideanSpace ℂ (Fin (K + l + 1) → α) :=
  openChainLeftGroundProjectionES A (K + l) -
    ((groundSpace A (K + l + 1)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection

omit [DecidableEq α] [Fintype α] in
/-- Membership in the left-window Hilbert subspace is exactly
`InLeftGround` after transport by the canonical `WithLp` equivalence. -/
@[simp] theorem mem_openChainLeftGroundSpaceES_iff (A : MPTensor α (Fin D)) (L : ℕ)
    (v : EuclideanSpace ℂ (Fin (L + 1) → α)) :
    v ∈ openChainLeftGroundSpaceES A L ↔
      InLeftGround A L (WithLp.linearEquiv 2 ℂ (NSiteSpace α (L + 1)) v) := by
  rw [openChainLeftGroundSpaceES, Submodule.mem_map_equiv]
  simp [InLeftGround, restrictLast]

omit [DecidableEq α] [Fintype α] in
/-- Membership in the tail-window Hilbert subspace is exactly `InTailGround`
after transport by the canonical `WithLp` equivalence. -/
@[simp] theorem mem_openChainTailGroundSpaceES_iff (A : MPTensor α (Fin D)) (K L : ℕ)
    (v : EuclideanSpace ℂ (Fin (K + L) → α)) :
    v ∈ openChainTailGroundSpaceES A K L ↔
      InTailGround A K L (WithLp.linearEquiv 2 ℂ (NSiteSpace α (K + L)) v) := by
  rw [openChainTailGroundSpaceES, Submodule.mem_map_equiv]
  simp [InTailGround]

omit [DecidableEq α] [Fintype α] in
/-- The whole ground space on \(\Lambda_{n+1}\) lies in the tail ground space
\(G_{\Lambda_{n+1}\setminus\Lambda_{n-l}}\), where \(n=K+l\). -/
theorem map_groundSpace_le_openChainTailGroundSpaceES [Finite α]
    {A : MPTensor α (Fin D)} {K l : ℕ} :
    ((groundSpace A (K + l + 1)).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap) ≤ openChainTailGroundSpaceES A K (l + 1) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro v hv
  rw [mem_map_groundSpace_iff] at hv
  rw [mem_openChainTailGroundSpaceES_iff]
  exact groundSpace_inTailGround A K (l + 1) hv

omit [DecidableEq α] in
/-- Projecting first onto the whole ground space and then onto the tail ground
space leaves the whole-ground projection unchanged. This is the reverse
projector composition required in the identity following Nachtergaele's
condition C3. -/
theorem openChainTailGroundProjection_comp_groundSpaceProjection
    {A : MPTensor α (Fin D)} {K l : ℕ} :
    openChainTailGroundProjectionES A K (l + 1) ∘L
        ((groundSpace A (K + l + 1)).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection =
      ((groundSpace A (K + l + 1)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap).starProjection := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  change (openChainTailGroundSpaceES A K (l + 1)).starProjection
      (((groundSpace A (K + l + 1)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection
          v) =
    ((groundSpace A (K + l + 1)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection v
  apply Submodule.starProjection_eq_self_iff.mpr
  exact map_groundSpace_le_openChainTailGroundSpaceES
    (Submodule.starProjection_apply_mem _ _)

omit [DecidableEq α] in
/-- The exact projector identity following Nachtergaele's condition C3:
\[
G_{\Lambda_{n+1}\setminus\Lambda_{n-l}}E_n
 =G_{\Lambda_{n+1}\setminus\Lambda_{n-l}}G_{\Lambda_n}
  -G_{\Lambda_{n+1}}.
\]
Here \(n=K+l\), \(n_l=l+1\), and \(0<K\), so every operator acts on the
physical open chain in the Hilbert space of \(\Lambda_{n+1}\). The projector
composition used in the proof is independent of block injectivity; the latter
is needed only to identify the MPS spaces in `openChainMartingaleDifferenceES`
with the physical open-parent ground spaces. -/
theorem openChainTailGroundProjection_comp_martingaleDifference [NeZero D]
    {A : MPTensor α (Fin D)} {K l : ℕ} :
    openChainTailGroundProjectionES A K (l + 1) ∘L
        openChainMartingaleDifferenceES A K l =
      openChainTailGroundProjectionES A K (l + 1) ∘L
          openChainLeftGroundProjectionES A (K + l) -
        ((groundSpace A (K + l + 1)).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection := by
  classical
  rw [openChainMartingaleDifferenceES, ContinuousLinearMap.comp_sub,
    openChainTailGroundProjection_comp_groundSpaceProjection]

end MPSTensor
