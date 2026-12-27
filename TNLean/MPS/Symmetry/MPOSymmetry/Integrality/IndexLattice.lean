/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.WeakIntegrality

/-!
# The lattice of correction indices

Suppose the correction automata of a finite MPO fusion ring have index valuations
in an additive subgroup `Λ`. Modulo twice that subgroup the squared indices of
the labels form a finite grading group. Each valuation vector therefore lies in
the saturation of `Λ`. For a self-dual label no saturation is needed.

## References

Wen, Inamura and Schäfer-Nameki, arXiv:2605.15194v1 §2.4, Theorem 2.1 (2.20),
give the index relation under their defect hypotheses. Here the hypotheses
are the periodic MPO fusion and adjoint rules of `IsMPOFusionUpToQCA`.
-/

@[expose] public section

open MPTensor MPSTensor

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}

/-- All values of a grading form a finite subgroup. An order in this
subgroup is bounded by the number of simple labels. -/
theorem IsFusionRing.grading_image (hN : IsFusionRing N e dual)
    {G : Type*} [AddCommGroup G] (f : ι → G)
    (h : ∀ a b c, N a b c ≠ 0 → f a + f b = f c) :
    (∃ H : AddSubgroup G, (H : Set G) = Set.range f ∧ Finite H) ∧
    ∀ a, ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card ι ∧ n • f a = 0 := by
  have hz : f e = 0 := by
    have h1 := h e e e (by rw [hN.unit_left]; decide)
    exact add_left_cancel (h1.trans (add_zero _).symm)
  let H : AddSubgroup G :=
    { carrier := Set.range f
      zero_mem' := ⟨e, hz⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        obtain ⟨c, hc⟩ := hN.exists_channel a b
        exact ⟨c, (h a b c hc).symm⟩
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        have ha := h a (dual a) e (by simp [hN.apply_unit])
        exact ⟨dual a, eq_neg_of_add_eq_zero_right (ha.trans hz)⟩ }
  let g : ι → H := fun a => ⟨f a, a, rfl⟩
  have hg : Function.Surjective g := fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩
  have hfin := Finite.of_surjective g hg
  refine ⟨⟨H, rfl, hfin⟩, fun a => ⟨addOrderOf (g a), addOrderOf_pos _, ?_, ?_⟩⟩
  · exact addOrderOf_le_card.trans ((Nat.card_le_card_of_surjective g hg).trans_eq
      (Nat.card_eq_fintype_card))
  · exact congrArg (fun x : H => (x : G)) (addOrderOf_nsmul_eq_zero (g a))

/-- Twice the lattice of possible correction valuations. -/
def doubledLattice (Λ : AddSubgroup (Nat.Primes → ℤ)) : AddSubgroup (Nat.Primes → ℤ) :=
  Λ.map (AddMonoidHom.id _ + AddMonoidHom.id _)

/-- The degree of a label modulo twice the correction lattice. -/
noncomputable def indexDegree {d D : ℕ} (Λ : AddSubgroup (Nat.Primes → ℤ)) (A : MPOTensor d D) :
    (Nat.Primes → ℤ) ⧸ doubledLattice Λ :=
  QuotientAddGroup.mk' _ (indexValuation A)

namespace IsMPOFusionUpToQCA

variable {d : ℕ} {χ : ι → ℕ} {O : ∀ a, MPOTensor d (χ a)}
  {χU : ∀ a b c, Fin (N a b c) → ℕ} {U : ∀ a b c j, MPOTensor d (χU a b c j)}
  {χV : ι → ℕ} {V : ∀ a, MPOTensor d (χV a)} [NeZero d]
  {Λ : AddSubgroup (Nat.Primes → ℤ)}

/-- Squared-index valuations grade the fusion ring modulo twice the correction lattice. -/
theorem indexDegree_add (h : IsMPOFusionUpToQCA O N e dual U V)
    (hU : ∀ a b c j, densityValuation (U a b c j) ∈ Λ)
    (a b c : ι) (hc : N a b c ≠ 0) :
    indexDegree Λ (O a) + indexDegree Λ (O b) = indexDegree Λ (O c) := by
  let j : Fin (N a b c) := ⟨0, Nat.pos_of_ne_zero hc⟩
  rw [indexDegree, indexDegree, indexDegree, ← map_add, h.indexValuation_add j,
    map_add, add_eq_left]
  apply (QuotientAddGroup.eq_zero_iff (N := doubledLattice Λ) _).mpr
  exact AddSubgroup.mem_map.mpr ⟨_, hU a b c j, (two_smul _ _).symm⟩

/-- The squared-index valuation is in the saturation of the correction lattice.
The positive multiplier is at most the number of labels. -/
theorem indexValuation_saturation (h : IsMPOFusionUpToQCA O N e dual U V)
    (hU : ∀ a b c j, densityValuation (U a b c j) ∈ Λ) (a : ι) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card ι ∧ ∃ y ∈ Λ, n • indexValuation (O a) = y + y := by
  obtain ⟨n, hn, hn', he⟩ := (h.isFusionRing.grading_image _ (h.indexDegree_add hU)).2 a
  rw [indexDegree, ← map_nsmul] at he
  obtain ⟨y, hy, hy'⟩ := AddSubgroup.mem_map.mp
    ((QuotientAddGroup.eq_zero_iff (N := doubledLattice Λ) _).mp he)
  exact ⟨n, hn, hn', y, hy, hy'.symm⟩

/-- The unit has squared index one. -/
theorem indexValuation_unit (h : IsMPOFusionUpToQCA O N e dual U V) :
    indexValuation (O e) = 0 := by
  have hρ : rankDensity (O e) = 1 := by
    rw [← rankDensity_idTensor (d := d)]
    exact rankDensity_eq_of_forall_mpo_eq fun n hn => by rw [h.mpo_unit n hn, mpo_idTensor]
  have hadj : rankDensity (physicalAdjointTensor (O e)) = 1 := by
    rw [← rankDensity_idTensor (d := d)]
    exact rankDensity_eq_of_forall_mpo_eq fun n hn => by
      rw [mpo_physicalAdjointTensor_eq_conjTranspose, h.mpo_unit n hn, mpo_idTensor,
        Matrix.conjTranspose_one]
  ext p
  simp only [indexValuation, densityValuation, rationalDensity, hρ, hadj,
    Pi.sub_apply, sub_self, Pi.zero_apply]

/-- For a self-dual label the correction on its unit channel determines its
whole squared-index valuation, including the parity of each prime. -/
theorem indexValuation_selfDual (h : IsMPOFusionUpToQCA O N e dual U V)
    {a : ι} (j : Fin (N a a e)) :
    indexValuation (O a) = densityValuation (U a a e j) := by
  have he := h.indexValuation_add j
  rw [h.indexValuation_unit, zero_add, two_smul] at he
  ext p
  have hp := congrFun he p
  simp only [Pi.add_apply] at hp
  lia

/-- Integer vectors independent after reduction modulo two are independent
over the integers. Successively divide the coefficients of a relation by two. -/
private theorem independent_of_mod_two {κ P : Type*} [Finite κ] (x : κ → P → ℤ)
    (hi : LinearIndependent (ZMod 2) (fun i p => (x i p : ZMod 2))) :
    LinearIndependent ℤ x := by
  let := Fintype.ofFinite κ
  have hd (f : κ → ℤ) (hf : ∑ i, f i • x i = 0) (i : κ) : 2 ∣ f i := by
    have he : ∑ i, (f i : ZMod 2) • (fun p => (x i p : ZMod 2)) = 0 := by
      ext p
      have hv : ∑ i, f i * x i p = 0 := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hf p
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_zero] using congrArg (Int.cast (R := ZMod 2)) hv
    have ht := Fintype.linearIndependent_iff.mp hi (fun i => (f i : ZMod 2)) he i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (f i) 2).mp ht
  have hall (n : ℕ) (f : κ → ℤ) (hf : ∑ i, f i • x i = 0) (i : κ) : 2 ^ n ∣ f i := by
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      choose g hg using hd f hf
      have hh : ∑ i, g i • x i = 0 := by
        simp only [hg, mul_smul, ← Finset.smul_sum] at hf
        exact (smul_eq_zero.mp hf).resolve_left (by decide)
      rw [hg, pow_succ']
      exact mul_dvd_mul_left _ (ih g hh)
  refine Fintype.linearIndependent_iff.mpr fun f hf i => ?_
  by_contra hn
  have he := Int.natAbs_dvd_natAbs.mpr (hall (f i).natAbs f hf i)
  rw [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl] at he
  exact Nat.not_le_of_lt Nat.lt_two_pow_self (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) he)

/-- Independent square classes among the squared dimensions require at least
as many independent directions of transport. -/
theorem squareClass_rank_le (h : IsMPOFusionUpToQCA O N e dual U V)
    (hU : ∀ a b c j, densityValuation (U a b c j) ∈ Λ)
    [Module.Finite ℤ Λ] {κ : Type*} [Fintype κ] (a : κ → ι) (n : κ → ℕ)
    (hn : ∀ i, perronFrobeniusDim N (a i) ^ 2 = n i)
    (hi : LinearIndependent (ZMod 2)
      (fun (i : κ) (p : Nat.Primes) => (multiplicity p.val (n i) : ZMod 2))) :
    Fintype.card κ ≤ Module.finrank ℤ Λ := by
  let x := fun i => indexValuation (O (a i))
  have hx : LinearIndependent ℤ x := by
    apply independent_of_mod_two
    convert hi using 1
    ext i p
    have hv := congrArg (Int.cast (R := ZMod 2)) (h.multiplicity_eq_indexValuation_add (hn i) p)
    simpa [x, show (2 : ZMod 2) = 0 by decide] using hv.symm
  choose m hm _ y hy he using fun i => h.indexValuation_saturation hU (a i)
  let w := fun i => (m i : ℤ)
  have hw : ∀ i, IsRightRegular (w i) := fun i => fun _ _ hmul =>
    mul_right_cancel₀ (show w i ≠ 0 by dsimp [w]; exact_mod_cast (hm i).ne') hmul
  let z : κ → Λ := fun i => ⟨y i, hy i⟩
  let φ : Λ →ₗ[ℤ] (Nat.Primes → ℤ) := (2 : ℤ) • (AddSubgroup.toIntSubmodule Λ).subtype
  have hφ : φ ∘ z = w • x := by
    funext i
    change (2 : ℤ) • y i = (m i : ℤ) • indexValuation (O (a i))
    rw [Nat.cast_smul_eq_nsmul, he, two_zsmul]
  have hz : LinearIndependent ℤ z := .of_comp φ (hφ.symm ▸ hx.smul_of_isRightRegular hw)
  exact hz.fintype_card_le_finrank

end IsMPOFusionUpToQCA
end MPOTensor
