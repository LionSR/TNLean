/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.ShortList
public import TNLean.PEPS.Approximation.Projection.TaggedTensor

/-!
# A pure PEPS retaining an average marginal exactly

Read one spin per data site in a larger configuration packed into the
physical letters of an open PEPS. If a data spin only affects its own
site, projection to product outcomes leaves all virtual bonds unchanged.
A short coherent sum, recorded on unused output sites, preserves the
average over all prescribed test placements exactly.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

variable {B V W T : Type} [Fintype B] [Fintype V] [DecidableEq V]
  [Fintype W] [Fintype T] [Nonempty T] {m q d : ℕ}
  (e : B ↪ Point m) (g : B ↪ V) (f : (V → Fin q) → Point m → Fin d)

/-- Once the exterior spins have been measured, the input letter of each
PEPS site depends only on the data spin at that site (if any). -/
def LocalRead : Prop :=
  ∀ z : Outcome g q, ∀ (x y : B → Fin q) (v : Point m),
    (∀ b, e b = v → x b = y b) → f (fill g z x) v = f (fill g z y) v

/-- Convert a folded PEPS into one pure PEPS on the original alphabet.
Only the mean over the placements is prescribed. The number of placements
and the number of discarded spins do not enter the bond overhead. -/
theorem exists_mean_patch [NeZero q] (root : Point m) (hf : LocalRead e g f)
    (w : T → W ↪ B) (hroom : records W q ≤ Fintype.card (Outcome e q))
    (A : Tensor (squareLatticeGraph m m) d) (a : ℂ) (ψ : Ket V q)
    (hψ : ∀ σ, ψ σ = a * pepsVector A (f σ)) :
    ∃ P : Tensor (squareLatticeGraph m m) q,
      (∀ l, P.bondDim l ≤ records W q * A.bondDim l) ∧ ‖pepsVector P‖ = ‖ψ‖ ∧
      ∑ t, marginal ((w t).trans e) (pepsVector P) = ∑ t, marginal ((w t).trans g) ψ := by
  classical
  obtain ⟨I, iI, z, c, hi, hmean⟩ := short_list g w ψ
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le (hi.trans hroom)
  let p (i : I) (v : Point m) (b : Fin q) := f (fill g (z i) (fun _ ↦ b)) v
  let P := Tensor.coherentSum (fun i ↦ tagged e A (p i) (tag i)) (fun i ↦ c i * a) root
  have hs (s : Outcome e q) (x : B → Fin q) :
      slice e (pepsVector P) s x =
        ∑ i, if s = tag i then (c i • slice g ψ (z i)) x else 0 := by
    unfold P
    rw [slice_coherent]
    apply Finset.sum_congr rfl
    intro i _
    have he : (fun v ↦ p i v (fill e s x v)) = f (fill g (z i) x) := by
      funext v
      exact hf _ _ x v fun b hb ↦ hb ▸ fill_in e s x b
    simp only [he, PiLp.smul_apply, smul_eq_mul, slice, hψ, mul_assoc]
  have ht : ∑ t, marginal ((w t).trans e) (pepsVector P) =
      ∑ t, marginal ((w t).trans g) ψ := by
    refine Eq.trans ?_ hmean
    exact Finset.sum_congr rfl fun t _ ↦
      tagged_marginal e tag (fun i ↦ c i • slice g ψ (z i)) _ hs (w t)
  refine ⟨P, fun l ↦ ?_, norm_eq_of_marginal_sum _ _ ht, ht⟩
  simp only [P, Tensor.bondDim_coherentSum, tagged, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  exact Nat.mul_le_mul_right _ hi

end TNLean.PEPS.Approximation.Projection
