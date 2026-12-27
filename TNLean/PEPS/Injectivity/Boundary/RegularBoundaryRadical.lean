/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundarySwap

/-!
# Degrees from projective kernels for groups of class at most two

If commutators are central, the trace of an irreducible representation
vanishes off the elements acting by scalars. Character orthogonality then
determines the degree from the number of such elements. We use matrix
blocks of the existing Wedderburn equivalence throughout.

## References

* Brooksbank, Maglione and Wilson, arXiv:1508.03033 (pairs of alternating forms).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MonoidAlgebra

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] (l : IrrepLabel G)

/-- The chosen irreducible action on a Wedderburn block. -/
def act : G →* Matrix (Fin l.dim) (Fin l.dim) ℂ where
  toFun g := l.block (MonoidAlgebra.single g 1)
  map_one' := by simp [← MonoidAlgebra.one_def, IrrepLabel.block]
  map_mul' g h := by rw [← IrrepLabel.block_mul, single_mul_single, mul_one]

/-- The projective kernel as a commutator test. -/
def radical (g : G) : Prop := ∀ x : G, act l (x * g * x⁻¹ * g⁻¹) = 1

theorem scalar_of_radical {g : G} (h : radical l g) :
    ∃ c : ℂ, act l g = c • (1 : Matrix (Fin l.dim) (Fin l.dim) ℂ) := by
  classical
  let z := l.centralIdem * MonoidAlgebra.single g 1
  have hz : ∀ a, z * a = a * z := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [mul_add, add_mul, ha, hb]
    | single x t =>
      apply (IrrepLabel.wedderburnEquiv G).injective
      funext k
      change k.block (z * _) = k.block (_ * z)
      rw [IrrepLabel.block_mul k z, IrrepLabel.block_mul k _ z, show k.block z = _ from
        IrrepLabel.block_centralIdem_mul l k _]
      by_cases hk : k = l
      · subst k
        rw [ite_eq_left rfl, show MonoidAlgebra.single x t = t • MonoidAlgebra.single x (1 : ℂ)
          by simp]
        have he : act l (x * g) = act l (g * x) := by
          have := congrArg (fun M => M * act l (g * x)) (h x)
          rw [← map_mul, one_mul, mul_assoc _ g⁻¹, inv_mul_cancel_left,
            inv_mul_cancel_right] at this
          exact this
        rw [map_mul, map_mul] at he
        simp only [IrrepLabel.block, map_smul, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
        exact congrArg (t • ·) he.symm
      · rw [ite_eq_right hk, Matrix.zero_mul, Matrix.mul_zero]
  obtain ⟨c, hc⟩ := IrrepLabel.exists_wedderburnEquiv_eq_scalar_of_central hz l
  change l.block z = _ at hc
  rw [show l.block z = _ from IrrepLabel.block_centralIdem_mul l l _, ite_eq_left rfl] at hc
  exact ⟨c, by simpa [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal, act] using hc⟩

private theorem trace_off_radical
    (hc : ∀ x y z : G, x * y * x⁻¹ * y⁻¹ * z = z * (x * y * x⁻¹ * y⁻¹))
    {g : G} (h : ¬ radical l g) : (act l g).trace = 0 := by
  unfold radical at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  have hz : radical l (x * g * x⁻¹ * g⁻¹) := by
    intro y
    rw [← hc x g y, mul_inv_cancel_right, mul_inv_cancel, map_one]
  obtain ⟨c, he⟩ := scalar_of_radical l hz
  have hn : c ≠ 1 := fun hh => hx (by rw [he, hh, one_smul])
  have ha := congrArg (fun M => (M * act l g).trace) he
  simp only [← map_mul, inv_mul_cancel_right, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, smul_eq_mul] at ha
  rw [map_mul, map_mul, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul] at ha
  exact (mul_eq_zero.mp (show (c - 1) * (act l g).trace = 0 by
    rw [sub_mul, one_mul, ← ha, sub_self])).resolve_left (sub_ne_zero.mpr hn)

private theorem trace_sq (g : G) (hg : radical l g) :
    (act l g⁻¹).trace * (act l g).trace = (l.dim : ℂ) ^ 2 := by
  obtain ⟨c, he⟩ := scalar_of_radical l hg
  have ha := congrArg Matrix.trace (show act l g⁻¹ * act l g = 1 by
    rw [← map_mul, inv_mul_cancel, map_one])
  rw [he, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, trace_one,
    Fintype.card_fin] at ha
  rw [he, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin]
  linear_combination (l.dim : ℂ) * ha

private theorem orthogonality :
    ∑ g : G, (act l g⁻¹).trace * (act l g).trace = (Fintype.card G : ℂ) := by
  classical
  have he : (∑ g : G, (l.centralIdem.coeff g) • MonoidAlgebra.single g 1) = l.centralIdem := by
    apply coeff_injective
    ext x
    simp [coeff_sum]
  have h := congrArg (fun a => (IrrepLabel.wedderburnEquiv G a l).trace) he
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, trace_sum, trace_smul,
    smul_eq_mul, IrrepLabel.wedderburnEquiv_centralIdem, Pi.single_eq_same, trace_one,
    Fintype.card_fin] at h
  apply mul_left_cancel₀ (show (l.dim : ℂ) ≠ 0 by exact_mod_cast l.dim_pos.ne')
  conv_rhs => rw [mul_comm, ← h]
  simp only [Finset.mul_sum, ← mul_assoc, IrrepLabel.card_mul_coeff_centralIdem]
  rfl

open scoped Classical in
/-- For central commutators the index of the projective kernel is the squared degree. -/
theorem degree_radical
    (hc : ∀ x y z : G, x * y * x⁻¹ * y⁻¹ * z = z * (x * y * x⁻¹ * y⁻¹)) :
    (univ.filter (radical l)).card * l.dim ^ 2 = Fintype.card G := by
  have h := orthogonality l
  rw [← Finset.sum_filter_of_ne (p := radical l) (fun g _ hne =>
    by_contra fun hg => hne (by rw [trace_off_radical l hc hg, mul_zero])),
    sum_congr rfl (fun g hg => trace_sq l g (mem_filter.mp hg).2), sum_const, nsmul_eq_mul] at h
  exact_mod_cast h

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- A central additive subgroup on which the representation is trivial. -/
def kills (f : A → G) : Prop := ∀ a, act l (f a) = 1

open scoped Classical in
/-- The Plancherel probability of acting trivially on an embedded central subgroup is its
reciprocal order. -/
theorem central_mass (f : A → G) (hf : ∀ a b, f (a + b) = f a * f b)
    (hi : ∀ a, f a = 1 ↔ a = 0) (hc : ∀ a g, f a * g = g * f a) :
    Fintype.card A * (∑ l : IrrepLabel G, if kills l f then l.dim ^ 2 else 0) =
      Fintype.card G := by
  classical
  have he (k : IrrepLabel G) :
      ∑ a, (act k (f a)).trace * (k.dim : ℂ) =
        (Fintype.card A : ℂ) * (if kills k f then (k.dim : ℂ) ^ 2 else 0) := by
    by_cases h : kills k f
    · simp [ite_eq_left h, show ∀ a, act k (f a) = 1 from h, pow_two]
    rw [ite_eq_right h, mul_zero]
    unfold kills at h
    push Not at h
    obtain ⟨x, hx⟩ := h
    have hr : radical k (f x) := by
      intro g
      rw [← hc x g, mul_inv_cancel_right, mul_inv_cancel, map_one]
    obtain ⟨c, he⟩ := scalar_of_radical k hr
    have hn : c ≠ 1 := fun hh => hx (by rw [he, hh, one_smul])
    apply (mul_eq_zero.mp (show (c - 1) * (∑ a, (act k (f a)).trace * (k.dim : ℂ)) = 0 from
      ?_)).resolve_left (sub_ne_zero.mpr hn)
    rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun a => ?_
    simp [hf, he, mul_assoc]
  have ht (a : A) :
      ∑ k : IrrepLabel G, (act k (f a)).trace * (k.dim : ℂ) =
        if a = 0 then (Fintype.card G : ℂ) else 0 := by
    have h := PermutationRepresentation.trace_groupAlgebraRep
      (PermutationRepresentation.regular G) (MonoidAlgebra.single (f a) 1)
    rw [PermutationRepresentation.trace_groupAlgebraRep_regular] at h
    simpa [act, PermutationRepresentation.multiplicity_regular, coeff_single, Finsupp.single_apply,
      show 1 = f a ↔ a = 0 by rw [eq_comm, hi], mul_ite] using h.symm
  have h := congrArg (fun t : A → ℂ => ∑ a, t a) (funext ht)
  rw [sum_comm, sum_ite_eq', ite_eq_left (mem_univ _)] at h
  simp_rw [he] at h
  rw [← Finset.mul_sum] at h
  exact_mod_cast h

end TNLean.PEPS.RegularBoundary
