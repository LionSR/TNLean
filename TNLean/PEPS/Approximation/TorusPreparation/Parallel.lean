/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Rotation
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Replicating a local operation

A product over the slots acts on every factor, and only on the
copies of the original support.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

open TorusExtension

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {q k : ℕ} [NeZero k] {S A B : Finset V} {u : EuclideanSpace ℂ (V → Fin q)}

variable {M : Matrix (V → Fin q) (V → Fin q) ℂ}

/-- Copies of one gate acting simultaneously on the replicas. -/
noncomputable def parallel (I : Type) [Fintype I] [DecidableEq I]
    (M : Matrix (V → Fin q) (V → Fin q) ℂ) :=
  ((Finset.univ : Finset I).toList.map fun i ↦
    placeAlong (X := Qudits (I × V) q) (slot i) M).prod

private theorem some_slots (l : List I) (hd : l.Nodup)
    (v : I → EuclideanSpace ℂ (V → Fin q)) :
    toEuclideanLin (l.map fun i ↦ placeAlong (X := Qudits (I × V) q)
      (slot i) M).prod (factors v) =
      factors (fun j ↦ if j ∈ l then toEuclideanLin M (v j) else v j) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.prod_cons, toEuclideanLin_mul_apply, ih hl, slot_action]
    apply congrArg TorusExtension.factors
    funext j
    by_cases h : j = i
    · subst j
      simp [hi]
    · simp [h]

theorem parallel_action (I : Type) [Fintype I] [DecidableEq I]
    (M : Matrix (V → Fin q) (V → Fin q) ℂ) (u : EuclideanSpace ℂ (V → Fin q)) :
    toEuclideanLin (parallel I M) (copies I u) = copies I (toEuclideanLin M u) := by
  unfold parallel
  change toEuclideanLin _ (factors (fun _ : I ↦ u)) =
    factors (fun _ : I ↦ toEuclideanLin M u)
  rw [some_slots _ (Finset.nodup_toList _)]
  simp

theorem parallel_unitary (I : Type) [Fintype I] [DecidableEq I]
    (hM : M ∈ unitaryGroup (V → Fin q) ℂ) :
    parallel I M ∈ unitaryGroup (I × V → Fin q) ℂ := by
  refine list_prod_mem ?_
  intro N h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact placeAlong_mem_unitaryGroup (X := Qudits (I × V) q) (slot i) hM

theorem parallel_support (I : Type) [Fintype I] [DecidableEq I]
    (hM : M ∈ supportedOperators (Qudits V q) S) :
    parallel I M ∈ supportedOperators (Qudits (I × V) q) (across I S) := by
  refine list_prod_mem ?_
  intro N h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  refine supportedOperators_mono ?_ (placeAlong_mem_supportedOperators_map
    (X := Qudits (I × V) q) (slot i) hM)
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
  exact mem_across.mpr hv

end TNLean.PEPS.TorusPreparation
