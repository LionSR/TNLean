/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.FusionRing

/-!
# Fusion subrings containing the adjoint subring

A set `P` of labels of a fusion ring that contains the unit and is closed under duality and under
the channels of products is a fusion ring with the same Perron–Frobenius dimensions. If `P`
contains every channel of every product `a × a*`, then the labels split into classes, `a ∼ b` when
`b` is a channel of `c × a` for some `c` in `P`, and every class has the same global dimension
`∑_{c ∈ P} d_c²`. The global dimension of `P` therefore divides that of the whole ring.

## Main definitions

* `MPOTensor.IsFusionSubring`.
* `MPOTensor.restrictFusion`.

## Main results

* `MPOTensor.IsFusionSubring.isFusionRing`.
* `MPOTensor.IsFusionSubring.perronFrobeniusDim_restrictFusion`.
* `MPOTensor.IsFusionSubring.exists_nat_sum_sq_eq_mul`.
-/

@[expose] public section

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}
  {P : ι → Prop}

/-- A set of labels that contains the unit and is closed under duality and under the channels of
products. -/
structure IsFusionSubring (N : ι → ι → ι → ℕ) (e : ι) (dual : ι → ι) (P : ι → Prop) : Prop where
  /-- the unit belongs to the subring -/
  unit : P e
  /-- closure under duality -/
  dual : ∀ {a}, P a → P (dual a)
  /-- closure under the channels of products -/
  mul : ∀ {a b c}, P a → P b → N a b c ≠ 0 → P c

/-- The fusion multiplicities among the labels of `P`. -/
def restrictFusion (N : ι → ι → ι → ℕ) (P : ι → Prop) (a b c : Subtype P) : ℕ :=
  N a b c

omit [DecidableEq ι] in
/-- A sum over all labels whose terms vanish outside `P` is a sum over `P`. -/
theorem sum_subtype_eq_sum {M : Type*} [AddCommMonoid M] [Fintype (Subtype P)] {f : ι → M}
    (hf : ∀ a, f a ≠ 0 → P a) : ∑ a : Subtype P, f a = ∑ a, f a := by
  classical
  rw [← Finset.sum_filter_of_ne (p := P) fun a _ => hf a]
  exact (Finset.sum_subtype _ (by simp) f).symm

namespace IsFusionSubring

variable [Fintype (Subtype P)]

/-- The labels of a fusion subring form a fusion ring. -/
theorem isFusionRing (hP : IsFusionSubring N e dual P) (hN : IsFusionRing N e dual) :
    IsFusionRing (restrictFusion N P) ⟨e, hP.unit⟩ (Subtype.map dual fun _ => hP.dual) where
  assoc a b c f := by
    simp only [restrictFusion]
    rw [sum_subtype_eq_sum (f := fun x => N a b x * N x c f)
        fun x hx => hP.mul a.property b.property (left_ne_zero_of_mul hx),
      sum_subtype_eq_sum (f := fun x => N b c x * N a x f)
        fun x hx => hP.mul b.property c.property (left_ne_zero_of_mul hx), hN.assoc]
  isFusionUnit a b := by
    simpa only [restrictFusion, Subtype.ext_iff] using hN.isFusionUnit (a : ι) (b : ι)
  dual_dual a := Subtype.ext (hN.dual_dual a)
  apply_unit a b := by
    simp only [restrictFusion, hN.apply_unit, Subtype.ext_iff, Subtype.map_coe]
  dual_anti a b c := hN.dual_anti a b c

/-- The Perron–Frobenius dimensions of a fusion subring are those of the whole ring. -/
theorem perronFrobeniusDim_restrictFusion (hP : IsFusionSubring N e dual P)
    (hN : IsFusionRing N e dual) (a : Subtype P) :
    perronFrobeniusDim (restrictFusion N P) a = perronFrobeniusDim N a := by
  refine perronFrobeniusDim_eq_of_isFusionCharacter
    (N := restrictFusion N P) (e := ⟨e, hP.unit⟩) (χ := fun a => perronFrobeniusDim N a)
    ⟨hN.isFusionCharacter_perronFrobeniusDim.1, fun a b => ?_⟩
    (fun a => hN.perronFrobeniusDim_pos a) a
  simp only [restrictFusion]
  rw [sum_subtype_eq_sum (f := fun c => (N a b c : ℝ) * perronFrobeniusDim N c) fun c hc =>
    hP.mul a.property b.property (by exact_mod_cast left_ne_zero_of_mul hc)]
  exact hN.isFusionCharacter_perronFrobeniusDim.2 a b

omit [Fintype (Subtype P)] in
/-- If `P` contains the channels of `a × a*` and `b` is a channel of `c × a` for some `c` in `P`,
then `P` contains every channel of `b × a*`. -/
theorem of_channel (hP : IsFusionSubring N e dual P) (hN : IsFusionRing N e dual)
    (hadj : ∀ a c, N a (dual a) c ≠ 0 → P c) {a b c x : ι} (hc : P c) (hb : N c a b ≠ 0)
    (hx : N b (dual a) x ≠ 0) : P x := by
  have h1 : ∑ y, N c a y * N y (dual a) x ≠ 0 := fun h =>
    mul_ne_zero hb hx (Finset.sum_eq_zero_iff.1 h b (Finset.mem_univ b))
  rw [hN.assoc] at h1
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact hP.mul hc (hadj a y (left_ne_zero_of_mul hy)) (right_ne_zero_of_mul hy)

/-- **The adjoint grading.** If a fusion subring `P` contains the channels of all the products
`a × a*`, its global dimension divides the global dimension of the whole ring. -/
theorem exists_nat_sum_sq_eq_mul (hP : IsFusionSubring N e dual P) (hN : IsFusionRing N e dual)
    (hadj : ∀ a c, N a (dual a) c ≠ 0 → P c) :
    ∃ n : ℕ, ∑ a, perronFrobeniusDim N a ^ 2 =
      n * ∑ a : Subtype P, perronFrobeniusDim N a ^ 2 := by
  classical
  have hchar := hN.isFusionCharacter_perronFrobeniusDim.2
  let S : Setoid ι :=
    { r := fun a b => ∃ c, P c ∧ N c a b ≠ 0
      iseqv :=
        { refl := fun a => ⟨e, hP.unit, by simp [hN.unit_left]⟩
          symm := fun {a b} ⟨c, hc, h⟩ => ⟨dual c, hP.dual hc, by rwa [← hN.frobenius_left]⟩
          trans := fun {a b f} ⟨c, hc, h⟩ ⟨c', hc', h'⟩ => by
            have h1 : ∑ y, N c a y * N c' y f ≠ 0 := fun h0 =>
              mul_ne_zero h h' (Finset.sum_eq_zero_iff.1 h0 b (Finset.mem_univ b))
            rw [← hN.assoc] at h1
            obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
            exact ⟨y, hP.mul hc' hc (left_ne_zero_of_mul hy), right_ne_zero_of_mul hy⟩ } }
  -- `∑_{c ∈ P} N_{ca}^b d_c` is `d_a d_b` if `a ∼ b` and zero otherwise
  have hsum : ∀ a b, ∑ c : Subtype P, (N c a b : ℝ) * perronFrobeniusDim N c =
      if S.r a b then perronFrobeniusDim N a * perronFrobeniusDim N b else 0 := fun a b => by
    split_ifs with hab
    · obtain ⟨c, hc, hb⟩ := hab
      rw [sum_subtype_eq_sum (f := fun x => (N x a b : ℝ) * perronFrobeniusDim N x) fun x hx => ?_]
      · simp only [fun x => hN.frobenius_right x a b]
        rw [← hchar, hN.perronFrobeniusDim_dual, mul_comm]
      · have h1 : N x a b ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hx
        rw [hN.frobenius_right] at h1
        exact hP.of_channel hN hadj hc hb h1
    · refine Finset.sum_eq_zero fun c _ => ?_
      have : N c a b = 0 := by
        by_contra h
        exact hab ⟨c, c.property, h⟩
      rw [this, Nat.cast_zero, zero_mul]
  have hclass : ∀ a, ∑ b with S.r a b, perronFrobeniusDim N b ^ 2 =
      ∑ c : Subtype P, perronFrobeniusDim N c ^ 2 := fun a => by
    refine mul_left_cancel₀ (hN.perronFrobeniusDim_pos a).ne' ?_
    calc perronFrobeniusDim N a * ∑ b with S.r a b, perronFrobeniusDim N b ^ 2
        = ∑ b, (∑ c : Subtype P, (N c a b : ℝ) * perronFrobeniusDim N c) *
            perronFrobeniusDim N b := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hsum]
          split_ifs <;> ring
      _ = ∑ c : Subtype P, perronFrobeniusDim N c *
            ∑ b, (N c a b : ℝ) * perronFrobeniusDim N b := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [← hchar]; ring
  refine ⟨Fintype.card (Quotient S), ?_⟩
  rw [← Finset.sum_fiberwise (g := fun a => Quotient.mk S a), ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h a =>
    rw [← hclass a]
    refine Finset.sum_congr (Finset.filter_congr fun b _ => ?_) fun _ _ => rfl
    rw [Quotient.eq]
    exact ⟨S.symm', S.symm'⟩

end IsFusionSubring

end MPOTensor
