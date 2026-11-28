/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Projection.TwoProjectionCompression
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.Tensor.GroundSpace.SuffixWindow

/-!
# Open-chain ground-projector geometry

This file defines the two open-chain ground spaces in Nachtergaele's
martingale condition C3 and proves that the corresponding projector defect
implies the generic Friedrichs-angle anticommutator estimate.

**Scope restriction (Nachtergaele C3):** This file formalizes only the open-chain
projector geometry and the implication from its defect to the Friedrichs and
anticommutator bounds. The geometric defect estimate and the choice of an overlap
length, measured in sites of the input tensor, satisfying the C3 threshold are proved
separately. Transport from this
open-chain statement to cyclic parent-Hamiltonian windows remains outside this
file; see `docs/paper-gaps/cpgsv21_martingale_overlap.tex`.

For the increasing intervals \(\Lambda_n = [1, n]\) in arXiv:cond-mat/9410110,
eq. (2.4), the two spaces are the ground conditions on \(\Lambda_n\) and on the tail
\(\Lambda_{n+1} \setminus \Lambda_{n-l}\) inside the common ambient chain
\(\Lambda_{n+1}\). Their
intersection is the ground space on \(\Lambda_{n+1}\).

## Main results

* `MPSTensor.openChainLeftGroundSpaceES` — the left-window ground space.
* `MPSTensor.openChainTailGroundSpaceES` — the tail-window ground space.
* `MPSTensor.openChainLeft_inf_tailGroundSpaceES` — their intersection is the
  longer open-chain ground space at the block-injectivity length.
* `MPSTensor.re_inner_openChain_anticommutator_ge_neg_of_groundProjection_defect` —
  the source-facing anticommutator consequence of the C3 projector defect.

## References

* B. Nachtergaele, arXiv:cond-mat/9410110, eqs. (2.4)--(2.5), Theorem 3,
  and Section 6.
-/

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
    (A : MPTensor α (Fin D)) (K l : ℕ) (_hInj : Kraus.IsNBlkInjective A l)
    (_hl : 0 < l) (_hK : 0 < K) :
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
/-- The left-window and tail-window ground spaces intersect in the longer
open-chain ground space.

With \(n = K + L₀\) and \(l = L₀\), this identifies the common range of
\(G_{\Lambda_n}\) and \(G_{\Lambda_{n+1} \setminus \Lambda_{n-l}}\) with
\(G_{\Lambda_{n+1}}\), as used in
Nachtergaele, arXiv:cond-mat/9410110, eq. (2.4). The proof is the existing
open-chain grow-back theorem at the block-injectivity length. -/
theorem openChainLeft_inf_tailGroundSpaceES [Finite α] [NeZero D]
    {A : MPTensor α (Fin D)} {K L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀)
    (hL₀ : 0 < L₀) :
    openChainLeftGroundSpaceES A (K + L₀) ⊓
      openChainTailGroundSpaceES A K (L₀ + 1) =
        ((groundSpace A (K + L₀ + 1)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext v
  rw [Submodule.mem_inf, mem_openChainLeftGroundSpaceES_iff,
    mem_openChainTailGroundSpaceES_iff, mem_map_groundSpace_iff]
  constructor
  · rintro ⟨hLeft, hTail⟩
    exact groundSpace_extend_right_of_isNBlkInjective hInj hL₀ hLeft hTail
  · intro hv
    exact ⟨groundSpace_inLeftGround A (K + L₀) hv,
      groundSpace_inTailGround A K (L₀ + 1) hv⟩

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
    {A : MPTensor α (Fin D)} {K l : ℕ} (hInj : Kraus.IsNBlkInjective A l)
    (hl : 0 < l) (hK : 0 < K) :
    openChainTailGroundProjectionES A K (l + 1) ∘L
        openChainMartingaleDifferenceES A K l hInj hl hK =
      openChainTailGroundProjectionES A K (l + 1) ∘L
          openChainLeftGroundProjectionES A (K + l) -
        ((groundSpace A (K + l + 1)).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection := by
  classical
  rw [openChainMartingaleDifferenceES, ContinuousLinearMap.comp_sub,
    openChainTailGroundProjection_comp_groundSpaceProjection]

set_option maxHeartbeats 800000 in
-- The expanded finite-dimensional projector statement requires extra elaboration budget.
set_option synthInstance.maxHeartbeats 100000 in
-- Finite-dimensional orthogonal-projection instances require additional synthesis budget.
omit [DecidableEq α] in
/-- Nachtergaele's open-chain ground-projector defect implies the
anticommutator lower bound for the complementary excitation projections.

Here the tail projector is \(G_{\Lambda_{n+1} \setminus \Lambda_{n-l}}\), the left
projector is \(G_{\Lambda_n}\), and the subtracted projector is
\(G_{\Lambda_{n+1}}\). Thus the hypothesis is the defect appearing in condition C3,
arXiv:cond-mat/9410110, eq. (2.4),
after identifying its common ground-space range. The later FNW transfer-mixing
estimate supplies the numerical bound on this defect; it is not asserted here. -/
theorem re_inner_openChain_anticommutator_ge_neg_of_groundProjection_defect
    [NeZero D] {A : MPTensor α (Fin D)} {K L₀ : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) {η : ℝ}
    (hDefect :
      ‖openChainTailGroundProjectionES A K (L₀ + 1) ∘L
          openChainLeftGroundProjectionES A (K + L₀) -
        ((groundSpace A (K + L₀ + 1)).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection‖ ≤ η)
    (v : EuclideanSpace ℂ (Fin (K + L₀ + 1) → α)) :
    -η *
        (RCLike.re
            (⟪(openChainTailGroundSpaceES A K (L₀ + 1))ᗮ.starProjection v, v⟫_ℂ) +
          RCLike.re
            (⟪(openChainLeftGroundSpaceES A (K + L₀))ᗮ.starProjection v, v⟫_ℂ)) ≤
      RCLike.re
          (⟪(openChainTailGroundSpaceES A K (L₀ + 1))ᗮ.starProjection v,
            (openChainLeftGroundSpaceES A (K + L₀))ᗮ.starProjection v⟫_ℂ) +
        RCLike.re
          (⟪(openChainLeftGroundSpaceES A (K + L₀))ᗮ.starProjection v,
            (openChainTailGroundSpaceES A K (L₀ + 1))ᗮ.starProjection v⟫_ℂ) := by
  classical
  let U := openChainTailGroundSpaceES A K (L₀ + 1)
  let V := openChainLeftGroundSpaceES A (K + L₀)
  have hInter : U ⊓ V = ((groundSpace A (K + L₀ + 1)).map (WithLp.linearEquiv 2 ℂ
      _).symm.toLinearMap) := by
    rw [inf_comm]
    exact openChainLeft_inf_tailGroundSpaceES hInj hL₀
  change ‖U.starProjection ∘L V.starProjection -
    ((groundSpace A (K + L₀ + 1)).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection‖ ≤ η at hDefect
  have hη : 0 ≤ η := (norm_nonneg _).trans hDefect
  have hAngle : Submodule.IsFriedrichsBound U V η := by
    apply Submodule.isFriedrichsBound_of_norm_starProjection_comp_sub_inf_starProjection_le
    simpa only [hInter] using hDefect
  exact
    Submodule.re_inner_anticommutator_starProjection_orthogonal_ge_neg_of_friedrichs_bound
      U V hη hAngle v

end MPSTensor
