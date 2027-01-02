/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.OpenBonds

/-!
# From a native square PEPS to an open patch

Pad each edge with unused labels up to a common bound `D`. Entries
with unused labels vanish. Restriction to the allowed assignments is
therefore the original tensor-network contraction, with no scalar loss.
-/

@[expose] public section

open ManyBody

namespace TNLean.PEPS.Approximation.Periodic

namespace OpenBonds

variable {m q D : ℕ} [NeZero D] (A : Tensor (squareLatticeGraph m m) q)

/-- Local test of all incident dimensions and missing outgoing ports. -/
def Allowed (p : Point m) (u : Fin D × Fin D)
    (f : IncidentEdge (squareLatticeGraph m m) p → Fin D) : Prop :=
  Ends 0 p u ∧ ∀ i, (f i).val < A.bondDim i.val

open Classical in
noncomputable def padded (p : Point m) (u : Fin D × Fin D)
    (f : IncidentEdge (squareLatticeGraph m m) p → Fin D) (s : Fin q) : ℂ :=
  if h : Allowed A p u f then A.component p (fun i ↦ ⟨_, h.2 i⟩) s else 0

/-- Embed a native tensor family in the four-leg convention. -/
noncomputable def patch (D : ℕ) [NeZero D] : Patch m q (Fin D) where
  boundary := 0
  entry p u d l := padded A p u (localRead p u d l)

theorem term (u : ArrayAt m (Fin D)) (σ : Point m → Fin q) (p : Point m) :
    (patch A D).term σ u p = padded A p (u p) (fun i ↦ read u i.val) (σ p) := by
  have he := funext (incident (0 : Fin D) u p)
  simp only [Patch.term, Patch.vertex, patch, he]

variable (hD : ∀ e, A.bondDim e ≤ D)

/-- Embed native edge assignments by padding each edge separately. -/
def encode (h : ∀ e, A.bondDim e ≤ D) (η : VirtualConfig A) : ArrayAt m (Fin D) :=
  write 0 (fun e ↦ (η e).castLE (h e))

theorem injective_encode : Function.Injective (encode A hD) := by
  intro η ξ he
  have h := congrArg read he
  simp only [encode, read_write] at h
  exact funext fun e ↦ Fin.ext (congrArg (@Fin.val D) (congrFun h e))

theorem on_image (η : VirtualConfig A) (σ : Point m → Fin q) (p : Point m) :
    (patch A D).term σ (encode A hD η) p = A.component p (fun i ↦ η i.val) (σ p) := by
  rw [term]
  simp only [encode, read_write]
  unfold padded
  split
  · rfl
  · rename_i he
    exact (he ⟨ends_write _ _ _, fun i ↦ (η i.val).isLt⟩).elim

theorem in_image (u : ArrayAt m (Fin D)) (σ : Point m → Fin q)
    (hu : ∏ p, (patch A D).term σ u p ≠ 0) : u ∈ Set.range (encode A hD) := by
  have hv (p : Point m) : Allowed A p (u p) (fun i ↦ read u i.val) := by
    by_contra hn
    apply hu
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [term, padded, dite_eq_right hn])
  let η : VirtualConfig A := fun e ↦ ⟨(read u e).val, (hv e.val.1).2 ⟨e, Or.inl rfl⟩⟩
  exact ⟨η, write_read fun p ↦ (hv p).1⟩

include hD in
/-- Padding preserves every physical coefficient exactly. -/
theorem value : (patch A D).value = stateCoeff A := by
  funext σ
  symm
  refine Fintype.sum_of_injective _ (injective_encode A hD) _ _ ?_ ?_
  · intro u hu
    exact by_contra fun hn ↦ hu (in_image A hD u σ hn)
  · exact fun η ↦ Fintype.prod_congr _ _ fun p ↦ (on_image A hD η σ p).symm

end OpenBonds

end TNLean.PEPS.Approximation.Periodic
