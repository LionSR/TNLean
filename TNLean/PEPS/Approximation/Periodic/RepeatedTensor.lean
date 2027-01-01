/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.GridWeight
public import TNLean.PEPS.Tensor.Torus.TorusSiteTensor
import Mathlib.Basic.Complex.BigOperators

/-!
# A single site tensor for all circumferences

Each virtual leg contains the two phase readings and one data
index. The coefficient of the resulting torus PEPS is an exact
coherent sum over grids. Only the contraction of the data indices
within a fixed grid remains.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Periodic

/-- The four virtual legs in the order used by `torusSiteTensor`. -/
abbrev Entry (D q : ℕ) := Fin D → Fin D → Fin D → Fin D → Fin q → ℂ

/-- A local data rule indexed by the two current phases.
The outgoing pair is ordered top, right. -/
abbrev Rule (b q : ℕ) (α : Type) := Phase b → α × α → α → α → Fin q → ℂ

abbrev Data (n : ℕ) (α : Type) := Site n → α × α

namespace Rule

variable {b q n : ℕ} {α : Type} [Fintype α]

/-- Both counters travel on every edge. -/
abbrev bond (b : ℕ) (α : Type) [Fintype α] := Fintype.card (Phase b × α)

theorem bond_eq (b : ℕ) (α : Type) [Fintype α] :
    bond b α = (b + 1) ^ 2 * Fintype.card α := by
  simp [bond, Phase, sq]

noncomputable def decode (b : ℕ) (α : Type) [Fintype α] :
    Fin (bond b α) ≃ Phase b × α := (Fintype.equivFin _).symm

noncomputable def vertex (R : Rule b q α) (up right down left : Phase b × α)
    (s : Fin q) : ℂ :=
  if Legal up.1 right.1 down.1 left.1 then
    (Grid.factor up.1 : ℂ) * R up.1 (up.2, right.2) down.2 left.2 s
  else 0

/-- The tensor has no position or circumference argument. -/
noncomputable def tensor (R : Rule b q α) : Entry (bond b α) q :=
  fun i j k l ↦ R.vertex (decode b α i) (decode b α j) (decode b α k) (decode b α l)

private noncomputable def splitBonds (b n : ℕ) (α : Type) [Fintype α] :
    ((Site n → Fin (bond b α)) × (Site n → Fin (bond b α))) ≃
      Wiring b n × Data n α :=
  let e := Equiv.arrowCongr (Equiv.refl (Site n)) (decode b α)
  (Equiv.prodComm _ _).trans <| (Equiv.prodCongr e e).trans <|
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans <|
      (Equiv.arrowCongr (Equiv.refl _) (Equiv.prodProdProdComm _ _ _ _)).trans <|
        Equiv.arrowProdEquivProdArrow _ _ _

variable [NeZero n]

private noncomputable def term (R : Rule b q α) (σ : Site n → Fin q)
    (w : Wiring b n) (u : Data n α) (v : Site n) : ℂ :=
  let d := (v.1, v.2 - 1)
  let l := (v.1 - 1, v.2)
  R.vertex ((w v).1, (u v).1) ((w v).2, (u v).2)
    ((w d).1, (u d).1) ((w l).2, (u l).2) (σ v)

/-- The data contraction after fixing all clock bonds. -/
noncomputable def contract (R : Rule b q α) (g : Grid b n) (σ : Site n → Fin q) : ℂ :=
  ∑ u : Data n α, ∏ v, R (g.read v) (u v) (u (v.1, v.2 - 1)).1 (u (v.1 - 1, v.2)).2 (σ v)

omit [Fintype α] in
private theorem valid_term (R : Rule b q α) (σ : Site n → Fin q) (g : Grid b n)
    (u : Data n α) :
    ∏ v, R.term σ g.wire u v = (g.amplitude : ℂ) *
      ∏ v, R (g.read v) (u v) (u (v.1, v.2 - 1)).1 (u (v.1 - 1, v.2)).2 (σ v) := by
  rw [← g.prod_factor, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact Fintype.prod_congr _ _ fun v ↦ ite_eq_left (g.valid v)

variable [Fact (2 < n)]

/-- The physical coefficients of one repeated tensor, without any
boundary postselection or extra physical systems. -/
theorem coefficient (R : Rule b q α) (σ : Site n → Fin q) :
    stateCoeff (torusSiteTensor R.tensor) σ =
      ∑ g : Grid b n, (g.amplitude : ℂ) * R.contract g σ := by
  rw [stateCoeff_torusSiteTensor, ← Fintype.sum_prod_type']
  trans ∑ p : Wiring b n × Data n α, ∏ v, R.term σ p.1 p.2 v
  · exact Fintype.sum_equiv (splitBonds b n α) _ _ (fun _ ↦ rfl)
  rw [Fintype.sum_prod_type, Grid.sum_wirings]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [contract, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ R.valid_term σ g u
  · intro a v hv
    exact Finset.sum_eq_zero fun u _ ↦ Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)

end Rule

end TNLean.PEPS.Approximation.Periodic
