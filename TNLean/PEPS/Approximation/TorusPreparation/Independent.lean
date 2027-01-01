/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Gates
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Simultaneous dilation on disjoint pieces

A formula for the action of a single gate on the original input
can be used for the whole layer. The other gates commute with both
that gate and the corresponding insertion matrix.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {A B S T C : Finset V} {x : EuclideanSpace ℂ (W → Fin q)} {f g : V ↪ W}

variable {l : List (Piece V)} {K : Insertions (Qudits V q)}
  {G : Piece V → Matrix (W → Fin q) (W → Fin q) ℂ}

omit [Fintype V] in
theorem factor_union (h : Disjoint S B) : factor q (S ∪ B) = factor q S * factor q B := by
  rw [factor, factor, factor, Fintype.card_congr (regionUnionEquiv (β := Qudits V q) h),
    Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (by positivity), Complex.ofReal_mul]

omit [Fintype V] in
theorem factor_empty : factor q (∅ : Finset V) = 1 := by
  have hd : Fintype.card (RegionConfig (Qudits V q) ∅) = 1 := by
    simp
  rw [factor, hd]
  simp

omit [Fintype V] in
theorem mem_missing {v : V} : v ∈ missing l ↔ ∃ i ∈ l, v ∈ i.B := by
  induction l with
  | nil => simp [missing]
  | cons i l ih => simp [show missing (i :: l) = i.B ∪ missing l from rfl, ih]

variable {i : Piece V}

theorem Gates.commute (hg : Gates f g l G)
    (hfg : Disjoint (Finset.univ.map f) (Finset.univ.map g))
    (hd : ∀ j ∈ l, Disjoint i.support j.support)
    {M : Matrix (W → Fin q) (W → Fin q) ℂ}
    (hm : M ∈ supportedOperators (Qudits W q) (footprint f g i)) :
    Commute M (l.map G).prod := by
  apply Commute.list_prod_right
  intro N hN
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hN
  exact commute_of_mem_supportedOperators_of_disjoint hm (hg j hj).2
    (footprints_disjoint hfg (hd j hj))

theorem Gates.simultaneous (hg : Gates f g l G)
    (hfg : Disjoint (Finset.univ.map f) (Finset.univ.map g))
    (hd : l.Pairwise fun i j ↦ Disjoint i.support j.support)
    (he : ∀ i ∈ l, toEuclideanLin (G i) x = factor q i.B •
      toEuclideanLin (placeAlong (X := Qudits W q) f (place i.support (K i))) x) :
    toEuclideanLin (l.map G).prod x =
      factor q (missing l) • toEuclideanLin (placeAlong (X := Qudits W q) f (joint K l)) x := by
  induction l with
  | nil => simp [joint, missing, factor_empty]
  | cons i l ih =>
    obtain ⟨hi, hd⟩ := List.pairwise_cons.mp hd
    have ht : Gates f g l G := fun j hj ↦ hg j (List.mem_cons_of_mem _ hj)
    have hc := ht.commute hfg hi (hg i List.mem_cons_self).2
    have hs := placeAlong_mem_supportedOperators_map (X := Qudits W q) f
      (place_mem_supportedOperators (K i))
    have hc' := ht.commute hfg hi (supportedOperators_mono Finset.subset_union_left hs)
    have hb : Disjoint i.B (missing l) := by
      apply Finset.disjoint_left.mpr
      intro v hv hv'
      obtain ⟨j, hj, hv'⟩ := mem_missing.mp hv'
      exact Finset.disjoint_left.mp (hi j hj) (Finset.mem_union_right _ hv)
        (Finset.mem_union_right _ hv')
    have he' := ih ht hd (fun j hj ↦ he j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons, List.prod_cons, hc.eq, toEuclideanLin_mul_apply, he i List.mem_cons_self,
      map_smul, ← toEuclideanLin_mul_apply, ← hc'.eq, toEuclideanLin_mul_apply, he', map_smul,
      ← toEuclideanLin_mul_apply, ← placeAlong_mul, smul_smul, ← factor_union hb]
    rfl

/-- A product of disjoint local unitaries realizes the full
insertion on the chosen input, retaining all auxiliary registers. -/
theorem simultaneous_dilation (hfg : Disjoint (Finset.univ.map f) (Finset.univ.map g))
    (hp : ∀ i ∈ l, BellOn f g i.B x) (hk : ∀ i, IsInsertion i.separate (K i))
    (hd : l.Pairwise fun i j ↦ Disjoint i.support j.support) :
    ∃ G : Piece V → Matrix (W → Fin q) (W → Fin q) ℂ, Gates f g l G ∧
      toEuclideanLin (l.map G).prod x =
        factor q (missing l) • toEuclideanLin (placeAlong (X := Qudits W q) f (joint K l)) x := by
  obtain ⟨G, hg, he⟩ := choose_gates hfg hp hk
  exact ⟨G, hg, hg.simultaneous hfg hd he⟩

end TNLean.PEPS.TorusPreparation
