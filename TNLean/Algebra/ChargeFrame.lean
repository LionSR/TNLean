/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ChargeSpin

/-!
# Extending a marked finite-index frame integrally

Suppose the tested charges generate a subgroup containing `J • L`.
If their candidate lifts match the pairings exactly and their labels
at level `J * k` with `k ≥ 2`, they come from a single integral isometry
of the pairings. No basis or finite rank is needed. The coverage
condition is imposed only in the reference.

This is the arithmetic step for the compressed tests of TNLean #11725.
-/

@[expose] public section

namespace ChargeSpectrum

open AddSubgroup (closure subset_closure)

variable {ι L M : Type*} [AddCommGroup L] [AddCommGroup M]
  {s : QuadraticForm ℤ L} {t : QuadraticForm ℤ M}
  {x : ι → L} {y : ι → M} {J k : ℕ}

/-- A marked frame of probe charges. The second list is only required to
match labels and the signed Gram matrix of the first. -/
structure IsMarkedFrame (s : QuadraticForm ℤ L) (t : QuadraticForm ℤ M)
    (x : ι → L) (y : ι → M) (J k : ℕ)
    (α : Residues (J * k) L ≃+ Residues (J * k) M) : Prop where
  index : J ≠ 0
  factor : 2 ≤ k
  cover : ∀ u, J • u ∈ closure (Set.range x)
  label : ∀ i, α (residue (J * k) (x i)) = residue (J * k) (y i)
  pair : ∀ i j, s.polarBilin (x i) (x j) = t.polarBilin (y i) (y j)

namespace IsMarkedFrame

variable {α : Residues (J * k) L ≃+ Residues (J * k) M}

private theorem lift (h : IsMarkedFrame s t x y J k α) (u : L) :
    ∃ v ∈ closure (Set.range y), α (residue (J * k) (J • u)) = residue (J * k) v ∧
      ∀ i, s.polarBilin (J • u) (x i) = t.polarBilin v (y i) := by
  have hu := h.cover u
  generalize J • u = a at hu ⊢
  induction hu using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact ⟨y i, subset_closure ⟨i, rfl⟩, h.label i, h.pair i⟩
  | zero => exact ⟨0, (closure _).zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨v, hv, he, hp⟩ := ha
    obtain ⟨w, hw, hf, hq⟩ := hb
    exact ⟨v + w, (closure _).add_mem hv hw, by simp [he, hf, hp, hq]⟩
  | neg a _ ha =>
    obtain ⟨v, hv, he, hp⟩ := ha
    exact ⟨-v, (closure _).neg_mem hv, by simp [he, hp]⟩

private theorem divide (h : IsMarkedFrame s t x y J k α)
    [t.polarBilin.IsPerfPair] {z : M} (hz : ∀ i, t.polarBilin z (y i) = 0) :
    ∃ w, z = k • w ∧ ∀ i, t.polarBilin w (y i) = 0 := by
  have hk : k ≠ 0 := by have := h.factor; omega
  have hd (v : M) : (k : ℤ) ∣ t.polarBilin z v := by
    obtain ⟨u, hu⟩ := residue_surjective _ (α.symm (residue (J * k) v))
    obtain ⟨w, hw, he, _⟩ := h.lift u
    have hw' (v : M) (hv : v ∈ closure (Set.range y)) : t.polarBilin z v = 0 := by
      induction hv using AddSubgroup.closure_induction with
      | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hz i
      | zero => simp
      | add _ _ _ _ a b => rw [map_add, a, b, add_zero]
      | neg _ _ a => rw [map_neg, a, neg_zero]
    rw [map_nsmul, hu, map_nsmul, α.apply_symm_apply, ← map_nsmul] at he
    obtain ⟨a, ha⟩ := (residue_eq_iff _ _ _).mp he
    have hn : (J : ℤ) ≠ 0 := by exact_mod_cast h.index
    refine ⟨t.polarBilin z a, mul_left_cancel₀ hn ?_⟩
    rw [← nsmul_eq_mul, ← map_nsmul, ha, map_add, hw' w hw, zero_add, map_nsmul,
      nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  obtain ⟨w, hw⟩ := sub_eq_nsmul_of_polar_eq (s := t) (x := z) (z := 0)
    (by exact_mod_cast hk : (k : ℤ) ≠ 0) fun v ↦ by
      rw [map_zero, LinearMap.zero_apply, Int.cast_zero]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hd v)
  rw [sub_zero] at hw
  refine ⟨w, hw, fun i ↦ (nsmul_right_inj hk).mp ?_⟩
  rw [smul_zero, ← LinearMap.smul_apply, ← map_nsmul, ← hw, hz]

/-- The candidate probes separate vectors under the spin pairing, even
though the finite-index condition was imposed only on the reference. -/
theorem separates (h : IsMarkedFrame s t x y J k α) [t.polarBilin.IsPerfPair]
    {u v : M} (he : ∀ i, t.polarBilin u (y i) = t.polarBilin v (y i)) : u = v := by
  have hz (i) : t.polarBilin (u - v) (y i) = 0 := by
    rw [map_sub, LinearMap.sub_apply, he, sub_self]
  have pow (m : ℕ) (z : M) (hzero : ∀ i, t.polarBilin z (y i) = 0) : ∃ w, z = k ^ m • w := by
    induction m generalizing z with
    | zero => exact ⟨z, by simp⟩
    | succ m ih =>
      obtain ⟨a, rfl, ha⟩ := h.divide hzero
      obtain ⟨b, rfl⟩ := ih a ha
      exact ⟨b, by rw [pow_succ', mul_smul]⟩
  apply sub_eq_zero.mp
  apply t.polarBilin.toPerfPair.injective
  ext z
  change t.polarBilin (u - v) z = t.polarBilin 0 z
  rw [map_zero, LinearMap.zero_apply]
  let m := (t.polarBilin (u - v) z).natAbs
  obtain ⟨w, hw⟩ := pow m (u - v) hz
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (k ^ m : ℕ))
  · exact ⟨t.polarBilin w z, by rw [hw, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]⟩
  · rw [Int.natAbs_natCast]
    exact (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_left h.factor _)

/-- Matching the frame over the larger modulus extends to a unique integral
isometry. The recorded charges need not themselves generate the full lattice. -/
theorem existsUnique_isometry (h : IsMarkedFrame s t x y J k α)
    [s.polarBilin.IsPerfPair] [t.polarBilin.IsPerfPair] :
    ∃! e : L ≃+ M, (∀ i, e (x i) = y i) ∧
      ∀ u v, s.polarBilin u v = t.polarBilin (e u) (e v) := by
  have interpolate (u : L) : ∃ w, ∀ i, s.polarBilin u (x i) = t.polarBilin w (y i) := by
    obtain ⟨v, _, he, hp⟩ := h.lift u
    obtain ⟨a, ha⟩ := residue_surjective _ (α (residue (J * k) u))
    rw [map_nsmul, map_nsmul, ← ha, ← map_nsmul] at he
    obtain ⟨z, hz⟩ := (residue_eq_iff _ _ _).mp he.symm
    rw [mul_smul, ← smul_add] at hz
    refine ⟨a + k • z, fun i ↦ (nsmul_right_inj h.index).mp ?_⟩
    have ht := hp i
    rwa [hz, map_nsmul, map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply] at ht
  choose f hf using interpolate
  let E := AddMonoidHom.mk' f (by
    intro a b
    apply h.separates
    intro i
    rw [map_add, LinearMap.add_apply, ← hf a, ← hf b, ← hf, map_add,
      LinearMap.add_apply])
  have mark (i : ι) : E (x i) = y i := by
    apply h.separates
    exact fun j ↦ (hf (x i) j).symm.trans (h.pair i j)
  have pair (a b : L) : s.polarBilin a b = t.polarBilin (E a) (E b) := by
    have H (z : L) (hz : z ∈ closure (Set.range x)) :
        s.polarBilin a z = t.polarBilin (E a) (E z) := by
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        rw [mark]
        exact hf a i
      | zero => simp
      | add _ _ _ _ hu hv => rw [map_add, map_add E, map_add, hu, hv]
      | neg _ _ hu => rw [map_neg, map_neg E, map_neg, hu]
    have he := H _ (h.cover b)
    rwa [map_nsmul, map_nsmul E, map_nsmul, nsmul_right_inj h.index] at he
  have inj : Function.Injective E := by
    intro u v he
    apply s.polarBilin.toPerfPair.injective
    ext z
    change s.polarBilin u z = s.polarBilin v z
    rw [pair, pair v, he]
  have surj : Function.Surjective E := by
    intro z
    obtain ⟨a, ha⟩ := s.polarBilin.toPerfPair.surjective
      ((t.polarBilin z).comp E.toIntLinearMap)
    refine ⟨a, h.separates fun i ↦ ?_⟩
    rw [← mark i, ← pair]
    exact LinearMap.congr_fun ha (x i)
  refine ⟨AddEquiv.ofBijective E ⟨inj, surj⟩, ⟨mark, pair⟩, ?_⟩
  rintro g ⟨hg, hp⟩
  ext u
  change g u = E u
  apply h.separates
  intro i
  rw [← hg i, ← hp, hg i]
  exact hf u i

end IsMarkedFrame

end ChargeSpectrum
