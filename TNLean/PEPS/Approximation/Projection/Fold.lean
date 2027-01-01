/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Physical
public import TNLean.PEPS.Approximation.Periodic.OpenSample

/-!
# Four spins at each site of the folded torus

Reflect both coordinates about the two open boundaries. The first
sheet is the initial square, with its original orientation. Regrouping
the four letters is an exact permutation of configurations and hence
an isometry of ket spaces.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

namespace Fold

abbrev Sheet := Bool × Bool

/-- The two preimages of a point, ordered by side of the fold. -/
def reflect (m : ℕ) : Fin m × Bool ≃ Fin (2 * m) where
  toFun a := if a.2 then ⟨2 * m - 1 - a.1.val, by omega⟩ else ⟨a.1.val, by omega⟩
  invFun x := if h : x.val < m then (⟨x.val, h⟩, false)
    else (⟨2 * m - 1 - x.val, by omega⟩, true)
  left_inv := by
    rintro ⟨x, b⟩
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      split <;> simp only [Prod.mk.injEq, Fin.ext_iff] <;> grind
  right_inv := by
    intro y
    dsimp only
    split <;> simp only [Bool.false_eq_true, ite_false, ite_true, Fin.ext_iff]
    omega

variable (m q : ℕ) [NeZero m]

def axis : Fin m × Bool ≃ ZMod (2 * m) := (reflect m).trans (cutAxis (2 * m)).symm

/-- Unfold a sheet coordinate into an original torus site. -/
def site : Point m × Sheet ≃ Site (2 * m) :=
  (Equiv.prodProdProdComm _ _ _ _).trans ((axis m).prodCongr (axis m))

/-- The initial sheet. -/
def first : Point m ↪ Site (2 * m) where
  toFun v := site m (v, (false, false))
  inj' := fun _ _ h ↦ (Prod.mk.inj ((site m).injective h)).1

theorem first_eq (v : Point m) :
    first m v = ((v.1.val : ZMod (2 * m)), (v.2.val : ZMod (2 * m))) := rfl

noncomputable def letter : (Sheet → Fin q) ≃ Fin (q ^ 4) :=
  Fintype.equivFinOfCardEq (by simp [Sheet])

noncomputable def pack :
    (Site (2 * m) → Fin q) ≃ (Point m → Fin (q ^ 4)) :=
  (Equiv.arrowCongr (site m).symm (Equiv.refl _)).trans
    ((Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) (letter q)))

theorem pack_apply (σ : Site (2 * m) → Fin q) (v : Point m) :
    pack m q σ v = letter q (fun s ↦ σ (site m (v, s))) := rfl

noncomputable def ket : Ket (Site (2 * m)) q ≃ₗᵢ[ℂ] Ket (Point m) (q ^ 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pack m q)

theorem unpack_apply (φ : Ket (Point m) (q ^ 4)) (σ : Site (2 * m) → Fin q) :
    (ket m q).symm φ σ = φ (pack m q σ) := by
  rw [ket, LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

/-- Once the other sheets and the unused sites are measured, the only
free argument of a letter is the corresponding first-sheet spin. -/
theorem localRead {B : Type} [Fintype B] (e : B ↪ Point m) :
    LocalRead e (e.trans (first m)) (pack m q) := by
  intro z x y v h
  rw [pack_apply, pack_apply]
  apply congrArg (letter q)
  funext s
  by_cases hv : site m (v,s) ∈ Finset.univ.map (e.trans (first m))
  · obtain ⟨b, -, hb⟩ := Finset.mem_map.mp hv
    rw [← hb, fill_in, fill_in]
    exact h b (Prod.mk.inj ((site m).injective hb)).1
  · rw [fill_out _ _ _ hv, fill_out _ _ _ hv]

end Fold

end TNLean.PEPS.Approximation.Projection
