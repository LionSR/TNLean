/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.Intervention
public import TNLean.MPS.Operator.Fusion.ZipperUniqueness
import TNLean.MPS.CanonicalForm.TraceQuotient.FiniteRingTraceAlgebra
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import TNLean.MPS.Symmetry.PeriodicRay.FiniteRingReconstruction
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.Operator.PairAlphabet

/-!
# Recovering the two individual layers

Fully marking the length-two and length-three rings gives two rank-one
tables in the upper/lower partition. Their two undetermined scales give
one reciprocal pair of scales on the original letters. The remaining
step is the finite-ring reconstruction theorem for the two layers.
-/

@[expose] public section

noncomputable section

open MPTensor MPSTensor Matrix
open scoped Matrix

namespace MPOTensor

variable {d D E D' E' n : ℕ} {A : MPOTensor d D} {B : MPOTensor d E}
  {A' : MPOTensor d D'} {B' : MPOTensor d E'}

/-- Fully marked ring. Fixing output and input on each site and inserting
one physical matrix unit per site leaves independently chosen words `x,y`
on the two layers. -/
def fullTable (A : MPOTensor d D) (B : MPOTensor d E) (n : ℕ) :
    Matrix (Fin n → Fin d × Fin d) (Fin n → Fin d × Fin d) ℂ :=
  fun x y => mpv A x * mpv B y

theorem fullTable_apply (x y : Fin n → Fin d × Fin d) :
    fullTable A B n x y =
      mpo A n (fun k => (x k).1) (fun k => (x k).2) *
      mpo B n (fun k => (y k).1) (fun k => (y k).2) := by
  rw [fullTable, mpv_eq_mpo, mpv_eq_mpo]

private theorem factors [NeZero D] [NeZero E]
    (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B) (hn : 1 ≤ n)
    (h : fullTable A B n = fullTable A' B' n) :
    ∃ c : ℂ, c ≠ 0 ∧
      (∀ x : Fin n → Fin d × Fin d, mpv A' x = c * mpv A x) ∧
      (∀ y : Fin n → Fin d × Fin d, mpv B' y = c⁻¹ * mpv B y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp (mpv_ne_zero_of_isNBlkInjective
    ((Kraus.isInjective_iff_isNBlkInjective_one _).mp hA) Nat.zero_lt_one hn)
  obtain ⟨y, hy⟩ := Function.ne_iff.mp (mpv_ne_zero_of_isNBlkInjective
    ((Kraus.isInjective_iff_isNBlkInjective_one _).mp hB) Nat.zero_lt_one hn)
  change mpv A x ≠ 0 at hx
  change mpv B y ≠ 0 at hy
  have he (i j : Fin n → Fin d × Fin d) : mpv A i * mpv B j = mpv A' i * mpv B' j :=
    congrArg (fun M => M i j) h
  have hx' : mpv A' x ≠ 0 := left_ne_zero_of_mul ((he x y) ▸ mul_ne_zero hx hy)
  have hy' : mpv B' y ≠ 0 := right_ne_zero_of_mul ((he x y) ▸ mul_ne_zero hx hy)
  refine ⟨mpv A' x / mpv A x, div_ne_zero hx' hx, ?_, ?_⟩
  · intro i
    apply mul_right_cancel₀ hy'
    rw [← he i y, mul_right_comm (_ / _), div_mul_eq_mul_div, ← he x y]
    field_simp
  · intro j
    apply mul_left_cancel₀ hx'
    rw [← he x j, ← mul_assoc, inv_div]
    field_simp

private theorem layer_gauge (hA : Kraus.IsInjective A) (hA' : Kraus.IsInjective A')
    {c₂ c₃ : ℂ} (h₂ : c₂ ≠ 0) (h₃ : c₃ ≠ 0)
    (hp : ∀ x : Fin 2 → Fin d × Fin d, mpv A' x = c₂ * mpv A x)
    (ht : ∀ x : Fin 3 → Fin d × Fin d, mpv A' x = c₃ * mpv A x) :
    IsGaugeRelated ((c₃ / c₂) • A) A' := by
  let e : Fin (d * d) ≃ Fin d × Fin d := finProdFinEquiv.symm
  have he {r} (M : MPOTensor d r) (hM : Kraus.IsInjective M) :
      Kraus.IsInjective (M ∘ e) := by
    rw [Kraus.IsInjective, e.surjective.range_comp]
    exact hM
  have hpair (i j) : (A' (e i) * A' (e j)).trace = c₂ * (A (e i) * A (e j)).trace := by
    simpa [mpv, coeff] using hp ![e i, e j]
  have htr (i j k) : (A' (e i) * A' (e j) * A' (e k)).trace =
      c₃ * (A (e i) * A (e j) * A (e k)).trace := by
    simpa [mpv, coeff, Matrix.mul_assoc] using ht ![e i, e j, e k]
  have hdim := bondDimension_eq_of_twoSite_trace_eq (he A hA) (he A' hA') c₂ h₂ hpair
  subst D'
  obtain ⟨X, hX⟩ := gaugeEquiv_smul_of_two_three_trace_eq (he A hA) (he A' hA')
    c₂ c₃ h₂ h₃ hpair htr
  refine ⟨X⁻¹.val, X.val, X.inv_val, X.val_inv, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  change (c₃ / c₂) • A (e j) * X⁻¹.val = X⁻¹.val * (A' ∘ e) j
  rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    show X⁻¹.val * X.val = 1 from X.inv_val, Matrix.one_mul]
  rfl

/-- Separate bond gauges and one reciprocal pair of scales are the only
freedom left by fully marking the two- and three-site rings. -/
theorem gauges_of_full_tables [NeZero D] [NeZero E]
    (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B)
    (hA' : Kraus.IsInjective A') (hB' : Kraus.IsInjective B')
    (hp : fullTable A B 2 = fullTable A' B' 2) (ht : fullTable A B 3 = fullTable A' B' 3) :
    ∃ c : ℂ, c ≠ 0 ∧ IsGaugeRelated (c • A) A' ∧ IsGaugeRelated (c⁻¹ • B) B' := by
  obtain ⟨x, hx, hx₁, hx₂⟩ := factors hA hB (by decide : 1 ≤ 2) hp
  obtain ⟨y, hy, hy₁, hy₂⟩ := factors hA hB (by decide) ht
  refine ⟨y / x, div_ne_zero hy hx, layer_gauge hA hA' hx hy hx₁ hy₁, ?_⟩
  simpa [div_eq_mul_inv, mul_comm] using
    layer_gauge hB hB' (inv_ne_zero hx) (inv_ne_zero hy) hx₂ hy₂

/-- Fully marking the two- and three-site rings determines the response to
every physical operator on every nonempty ring, including windows of any size. -/
theorem full_tables_iff_all_insertions [NeZero D] [NeZero E]
    (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B)
    (hA' : Kraus.IsInjective A') (hB' : Kraus.IsInjective B') :
    (fullTable A B 2 = fullTable A' B' 2 ∧ fullTable A B 3 = fullTable A' B' 3) ↔
      ∀ n, 0 < n → ∀ H : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
        mpo A n * H * mpo B n = mpo A' n * H * mpo B' n := by
  constructor
  · rintro ⟨hp, ht⟩ n hn H
    obtain ⟨c, hc, h₁, h₂⟩ := gauges_of_full_tables hA hB hA' hB' hp ht
    have he {r s} {U : MPOTensor d r} {V : MPOTensor d s} {z : ℂ}
        (h : IsGaugeRelated (z • U) V) : mpo V n = z ^ n • mpo U n :=
      mpo_eq_pow_smul_of_forall_trace_evalWord z (fun w _ =>
        (h.trace_evalWord_eq w).symm.trans (trace_evalWord_smul _ _ _)) hn
    rw [he h₁, he h₂, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hc), one_smul]
  · intro h
    have he (n : ℕ) (hn : 0 < n) : fullTable A B n = fullTable A' B' n := by
      ext x y
      rw [fullTable_apply, fullTable_apply]
      have hh := congrArg (fun M => M (fun i => (x i).1) (fun i => (y i).2))
        (h n hn (single (fun i => (x i).2) (fun i => (y i).1) 1))
      simpa only [Matrix.mul_apply, single_apply, ite_and, mul_ite, ite_mul, mul_zero,
        zero_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hh
    exact ⟨he 2 (by decide), he 3 (by decide)⟩

end MPOTensor
