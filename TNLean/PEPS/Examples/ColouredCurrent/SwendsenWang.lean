/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.Gap

/-!
# Swendsen–Wang comparison at criticality

Open edges are sampled from the spins, then spins from the open edges.
The dual torus has nine colours and bond parameter `3/4`. An eigenfunction
of nonzero eigenvalue descends to the current fields. Its Dirichlet form
is the mean-square error given the open edges.

Gheissari and Lubetzky, arXiv:1607.02182v3, Theorem 2, Remark 1.1 and §2.4,
supply the external slow mode. The finite comparison below is unconditional.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace TNLean.PEPS.ColouredCurrent

open ManyBody
open scoped Matrix.Norms.L2Operator

/-- Uniform conditional mean on a fiber, with zero on empty fibers. -/
def predict {A B : Type*} [Fintype A] [DecidableEq B] (g : A → B) (f : A → ℝ)
    (y : B) : ℝ :=
  (∑ x, if g x = y then f x else 0) / ∑ x, if g x = y then 1 else 0

private theorem sum_predict {A B : Type*} [Fintype A] [Finite B] [DecidableEq B]
    (g : A → B) (f : A → ℝ) (h : B → ℝ) :
    (∑ x, predict g f (g x) * h (g x)) = ∑ x, f x * h (g x) := by
  let := Fintype.ofFinite B
  rw [← Finset.sum_fiberwise Finset.univ g, ← Finset.sum_fiberwise Finset.univ g
    (fun x ↦ f x * h (g x))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  let S := Finset.univ.filter fun x ↦ g x = y
  calc
    _ = ∑ _ ∈ S, predict g f y * h y :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ x ∈ S, f x * h y := by
      by_cases hs : S.Nonempty
      · have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
        rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, predict,
          ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          mul_div_cancel₀ _ hn]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
    _ = _ := Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]

variable {n : ℕ} [NeZero n]

local notation "T" => TorusVertex n n

open Classical in
/-- Conditional spin-test mean for a fixed open edge set. -/
def bondMean (f : Spins n → ℝ) : Bonds n Bool → ℝ :=
  predict (fun x : Sample n ↦ openBonds (bonds x)) (fun x ↦ f x.val.1)

open Classical in
/-- One full discrete Swendsen–Wang update of the spin test. -/
def sw (f : Spins n → ℝ) : Spins n → ℝ :=
  predict (fun x : Sample n ↦ x.val.1) (fun x ↦ bondMean f (openBonds (bonds x)))

private def shift (c : ZMod 9) (x : Sample n) : Sample n :=
  ⟨((fun u ↦ x.val.1 u + c), x.val.2), by
    have hh : horizontal (fun u ↦ x.val.1 u + c) = horizontal x.val.1 := by
      ext; simp [horizontal]
    have hv : vertical (fun u ↦ x.val.1 u + c) = vertical x.val.1 := by
      ext; simp [vertical]
    exact ⟨hh.trans x.property.1, hv.trans x.property.2⟩⟩

private def shiftPerm (c : ZMod 9) : Equiv.Perm (Sample n) where
  toFun := shift c
  invFun := shift (-c)
  left_inv _ := Subtype.ext (Prod.ext (funext fun _ ↦ add_neg_cancel_right _ _) rfl)
  right_inv _ := Subtype.ext (Prod.ext (funext fun _ ↦ neg_add_cancel_right _ _) rfl)

/-- Every output of the chain is invariant under global cyclic colour shifts. -/
theorem sw_shift (f : Spins n → ℝ) (s : Spins n) (c : ZMod 9) :
    sw f (fun u ↦ s u + c) = sw f s := by
  classical
  have he (g : Sample n → ℝ) (hg : ∀ x, g (shift c x) = g x) :
      (∑ x : Sample n, if x.val.1 = (fun u ↦ s u + c) then g x else 0) =
        ∑ x : Sample n, if x.val.1 = s then g x else 0 := by
    refine Fintype.sum_equiv (shiftPerm c).symm _ _ ?_
    intro x
    have hi : x.val.1 = (fun u ↦ s u + c) ↔ (shift (-c) x).val.1 = s := by
      simp only [funext_iff, shift, ← sub_eq_add_neg, sub_eq_iff_eq_add]
    have he' : g x = g (shift (-c) x) :=
      (congrArg g ((shiftPerm c).apply_symm_apply x)).symm.trans (hg _)
    change _ = if (shift (-c) x).val.1 = s then g (shift (-c) x) else 0
    split_ifs <;> first | exact he' | rfl | tauto
  exact congrArg₂ (· / ·)
    (he (fun x ↦ bondMean f (openBonds (bonds x))) (fun _ ↦ rfl))
    (he (fun _ ↦ 1) (fun _ ↦ rfl))

open Classical in
/-- Unnormalized Dirichlet form of the full spin update. -/
theorem sw_error (f : Spins n → ℝ) :
    (∑ x : Sample n, (f x.val.1 - bondMean f (openBonds (bonds x))) ^ 2) =
      ∑ s, pottsWeight s * (f s * (f s - sw f s)) := by
  let F (x : Sample n) := f x.val.1
  let B (x : Sample n) := bondMean f (openBonds (bonds x))
  have h1 : ∑ x, B x * B x = ∑ x, F x * B x :=
    sum_predict (fun x : Sample n ↦ openBonds (bonds x)) F (bondMean f)
  have h2 : ∑ x : Sample n, sw f x.val.1 * F x = ∑ x, B x * F x :=
    sum_predict (fun x : Sample n ↦ x.val.1) B f
  rw [← sum_sample_spins (fun s ↦ f s * (f s - sw f s))]
  change (∑ x, (F x - B x) ^ 2) = ∑ x, F x * (F x - sw f x.val.1)
  simp only [sq, sub_mul, mul_sub, Finset.sum_sub_distrib, h1, ← h2]
  simp [mul_comm]


variable [Fact (1 < n)] {ι : Type*} [Fintype ι] {S : ι → Finset (TorusVertex n n)}
variable (Φ : ManyBody.Interaction (fun _ : TorusVertex n n ↦ Fin (12 ^ 4)) S) {E δ ε : ℝ}

/-- **Comparison with a Swendsen–Wang eigenvalue.** For every Hermitian
Hamiltonian having exactly the 81 winding states as its ground space,
a centered nonzero eigenfunction of the spin update with eigenvalue `1-ε ≠ 0`
bounds the gap by the indicated weighted interaction strength times `ε`.
No diameter, frustration-freeness or translation invariance is assumed. -/
theorem gap_le_sw (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E δ)
    (hker : groundSpace Φ.hamiltonian E = (toEuclideanLin (parent charge number n)).ker)
    (f : Spins n → ℝ) (hf : ∑ s, pottsWeight s * f s = 0)
    (hn : 0 < ∑ s, pottsWeight s * f s ^ 2) (hε : ε < 1)
    (he : ∀ s, sw f s = (1 - ε) * f s) :
    δ ≤ (∑ i, ‖Φ.term i‖ * (2 * ((144 : ℝ) ^ (S i).card) ^ 2)) * ε := by
  classical
  have hshift (s c) : f (fun u ↦ s u + c) = f s := by
    apply mul_left_cancel₀ (sub_pos.mpr hε).ne'
    rw [← he, ← he, sw_shift]
  obtain ⟨F, hF⟩ := exists_descended f hshift
  have htest (x : Sample n) : F (currents (bonds x)) = f x.val.1 := by
    change F (charge ∘ x.val.2.1, charge ∘ x.val.2.2) = _
    rw [← x.property.1, ← x.property.2, hF]
  have hc : ∑ z : ZeroSector n, F (currents z) = 0 := by
    apply mul_left_cancel₀ (by norm_num : (9 : ℝ) ≠ 0)
    rw [← sum_sample_bonds (fun z ↦ F (currents z)), mul_zero]
    simp only [htest, sum_sample_spins, hf]
  have hh := gap_current_le Φ hH hgap hker F (bondMean f) hc
  have hu : 9 * (∑ z : ZeroSector n, F (currents z) ^ 2) =
      ∑ s, pottsWeight s * f s ^ 2 := by
    rw [← sum_sample_bonds (fun z ↦ F (currents z) ^ 2),
      ← sum_sample_spins (fun s ↦ f s ^ 2)]
    simp only [htest]
  have hd : 9 * (∑ z : ZeroSector n, (F (currents z) - bondMean f (openBonds z)) ^ 2) =
      ε * ∑ s, pottsWeight s * f s ^ 2 := by
    rw [← sum_sample_bonds (fun z ↦ (F (currents z) - bondMean f (openBonds z)) ^ 2)]
    simp only [htest]
    rw [sw_error, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [he]; ring
  apply le_of_mul_le_mul_right _ hn
  rw [mul_assoc _ ε, ← hd, ← hu, mul_left_comm δ, mul_left_comm _ 9]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

end TNLean.PEPS.ColouredCurrent
