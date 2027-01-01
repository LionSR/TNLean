/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ChargeSpin
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.Tactic.Ring

/-!
# Lifting finite shift phases to the marked bulk

For the charge lattice `L`, the bulk of all shifts of order dividing `n` has
group `L / n² L`, spin modulo `n²`, and electric subgroup `n L / n² L`.
The phase after `n` twists is spin modulo `n` on the quotient `L / n L`.

Every identification of quotient labels preserving the latter phase lifts
to an identification of bulk groups preserving spin and the reduction map.
This includes even orders and uses no energy function. This is the finite
quadratic group part of the inverse problem of TNLean #11725.
-/

@[expose] public section

namespace ChargeSpectrum

open QuadraticMap (polar)

variable {L M : Type*} [AddCommGroup L] [AddCommGroup M] {n : ℕ}
  {s : QuadraticMap ℤ L ℤ} {t : QuadraticMap ℤ M ℤ}

/-- The change in spin from adding a multiple to a representative. -/
theorem spin_add_nsmul (s : QuadraticMap ℤ L ℤ) (n : ℕ) (x y : L) :
    s (x + n • y) = s x + n * polar s y x + n * n * s y := by
  rw [QuadraticMap.map_add s x, ← Nat.cast_smul_eq_nsmul ℤ, s.map_smul, s.polar_smul_right,
    zsmul_eq_mul, zsmul_eq_mul, QuadraticMap.polar_comm s y x]
  push_cast
  ring

/-- The spin modulo the level depends only on the residue class. -/
theorem spin_eq_of_residue_eq (s : QuadraticMap ℤ L ℤ) {x y : L}
    (h : residue n x = residue n y) : (s x : ZMod n) = s y := by
  obtain ⟨z, rfl⟩ := (residue_eq_iff n x y).mp h
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mpr
  exact ⟨-polar s z y - n * s z, by rw [spin_add_nsmul]; ring⟩

private theorem divide_form (hn : n ≠ 0) (q : QuadraticMap ℤ L ℤ)
    (hd : ∀ x, (n : ℤ) ∣ q x) :
    ∃ u : QuadraticMap ℤ L ℤ, ∀ x, q x = n * u x := by
  choose u hu using hd
  have hne : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have hp (x y : L) : (n : ℤ) * polar u x y = polar q x y := by
    rw [polar, polar, hu, hu, hu]
    ring
  have hq (a : ℤ) (x : L) : u (a • x) = (a * a) • u x := by
    apply mul_left_cancel₀ hne
    rw [← hu, q.map_smul, hu, zsmul_eq_mul, zsmul_eq_mul]
    ring
  refine ⟨QuadraticMap.ofPolar u hq ?_ ?_, hu⟩
  · intro x y z
    apply mul_left_cancel₀ hne
    rw [mul_add, hp, hp, hp, q.polar_add_left]
  · intro a x y
    apply mul_left_cancel₀ hne
    rw [hp, q.polar_smul_left, ← hp, zsmul_eq_mul, zsmul_eq_mul]
    ring

/-- Correcting an integral lift by a multiple of the level gains a second
power of the level in the spin congruence. -/
private theorem improve [Module.Free ℤ L] [s.polarBilin.IsPerfPair] (hn : n ≠ 0)
    (f : L →ₗ[ℤ] M) (hf : ∀ x, (s x : ZMod n) = t (f x)) :
    ∃ g : L →+ M, ∀ x, residue n (g x) = residue n (f x) ∧
      (s x : ZMod (n * n)) = t (g x) := by
  obtain ⟨u, hu⟩ := divide_form hn (s - t.comp f) fun x ↦
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp (hf x).symm
  obtain ⟨A, hA⟩ := LinearMap.BilinMap.toQuadraticMap_surjective u
  let w := s.polarBilin.toPerfPair.symm.toLinearMap.comp A
  have hw (x : L) : s x - t (f x) = n * polar s (w x) x := by
    have he : s.polarBilin (w x) x = u x := by
      simp only [w, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.apply_symm_toPerfPair_self, ← hA, LinearMap.BilinMap.toQuadraticMap_apply]
    rw [← QuadraticMap.polarBilin_apply_apply, he]
    exact hu x
  refine ⟨f.toAddMonoidHom + n • (f.comp w).toAddMonoidHom, fun x ↦ ?_⟩
  change residue n (f x + n • f (w x)) = residue n (f x) ∧
    (s x : ZMod (n * n)) = t (f x + n • f (w x))
  refine ⟨(residue_eq_iff _ _ _).mpr ⟨_, rfl⟩, ?_⟩
  have hp : (s.polarBilin (w x) x : ZMod n) = t.polarBilin (f (w x)) (f x) := by
    simp only [QuadraticMap.polarBilin_apply_apply, polar, Int.cast_sub, hf, map_add]
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp hp
  simp only [QuadraticMap.polarBilin_apply_apply] at hz
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (n * n)).mpr
  refine ⟨z + t (f (w x)), ?_⟩
  rw [spin_add_nsmul, Nat.cast_mul, sub_eq_iff_eq_add.mp (hw x), sub_eq_iff_eq_add.mp hz]
  ring

private theorem lift_equiv [Module.Free ℤ M] (hn : n ≠ 0)
    (α : Residues n L ≃+ Residues n M) (g : L →+ M)
    (hg : ∀ x, α (residue n x) = residue n (g x)) :
    ∃ β : Residues (n * n) L ≃+ Residues (n * n) M,
      ∀ x, β (residue (n * n) x) = residue (n * n) (g x) := by
  let b : Residues (n * n) L →+ Residues (n * n) M :=
    QuotientAddGroup.map _ _ g (by
      rintro _ ⟨x, rfl⟩
      exact ⟨g x, (map_nsmul g (n * n) x).symm⟩)
  have hb (x : L) : b (residue (n * n) x) = residue (n * n) (g x) := rfl
  have hdiv (x : L) (hx : ∃ y, g x = n • y) : ∃ z, x = n • z := by
    rw [← residue_eq_zero_iff]
    apply α.injective
    rw [hg, map_zero, residue_eq_zero_iff]
    exact hx
  have hinj : Function.Injective b := by
    let _ : HasUniqueDiv M := .of_isTorsionFree ℤ M
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro a ha
    obtain ⟨x, rfl⟩ := residue_surjective _ a
    change b (residue (n * n) x) = 0 at ha
    rw [hb, residue_eq_zero_iff] at ha
    obtain ⟨y, hy⟩ := ha
    rw [mul_smul] at hy
    obtain ⟨z, rfl⟩ := hdiv x ⟨_, hy⟩
    rw [map_nsmul, nsmul_right_inj hn] at hy
    obtain ⟨w, rfl⟩ := hdiv z ⟨_, hy⟩
    exact (residue_eq_zero_iff _ _).mpr ⟨w, (mul_smul _ _ _).symm⟩
  have step (y : M) : ∃ x z, y = g x + n • z := by
    obtain ⟨x, hx⟩ := residue_surjective n (α.symm (residue n y))
    exact ⟨x, (residue_eq_iff _ _ _).mp (by rw [← hg, hx, α.apply_symm_apply])⟩
  have hsur : Function.Surjective b := by
    intro a
    obtain ⟨y, rfl⟩ := residue_surjective _ a
    obtain ⟨x, z, rfl⟩ := step y
    obtain ⟨v, w, rfl⟩ := step z
    refine ⟨residue _ (x + n • v), ?_⟩
    rw [hb, eq_comm, residue_eq_iff]
    exact ⟨w, by rw [map_add, map_nsmul, smul_add, mul_smul, add_assoc]⟩
  exact ⟨AddEquiv.ofBijective b ⟨hinj, hsur⟩, hb⟩

/-- A bulk group isometry over an identification of the quotient flux labels.
The spin on the bulk group is encoded by a residue with denominator `n²`. -/
def IsBulkLift (s : QuadraticMap ℤ L ℤ) (t : QuadraticMap ℤ M ℤ)
    (α : Residues n L ≃+ Residues n M)
    (β : Residues (n * n) L ≃+ Residues (n * n) M) : Prop :=
  ∀ x y, β (residue (n * n) x) = residue (n * n) y →
    α (residue n x) = residue n y ∧ (s x : ZMod (n * n)) = t y

/-- An additive matching of flux labels preserves the level-`n` phases if and only
if it lifts to a spin-preserving matching of the level-`n²` bulk labels commuting
with reduction. In particular the electric subgroup, the kernel of reduction,
is preserved. No choice of a section of the flux labels is part of the test. -/
theorem spin_eq_iff_exists_bulk_isometry [Module.Free ℤ L] [Module.Free ℤ M]
    [s.polarBilin.IsPerfPair] (hn : n ≠ 0) (α : Residues n L ≃+ Residues n M) :
    (∀ x y, α (residue n x) = residue n y → (s x : ZMod n) = t y) ↔
      ∃ β, IsBulkLift s t α β := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Module.projective_lifting_property
      (residue (L := M) n).toIntLinearMap
      (α.toAddMonoidHom.comp (residue n)).toIntLinearMap (residue_surjective n)
    have he (x : L) : α (residue n x) = residue n (f x) :=
      (LinearMap.congr_fun hf x).symm
    obtain ⟨g, hg⟩ := improve (s := s) (t := t) hn f fun x ↦ h _ _ (he x)
    have hα (x : L) := (he x).trans (hg x).1.symm
    obtain ⟨β, hβ⟩ := lift_equiv hn α g hα
    refine ⟨β, ?_⟩
    intro x y hxy
    rw [hβ] at hxy
    refine ⟨(hα x).trans ?_, (hg x).2.trans (spin_eq_of_residue_eq t hxy)⟩
    obtain ⟨z, hz⟩ := (residue_eq_iff _ _ _).mp hxy
    exact (residue_eq_iff _ _ _).mpr ⟨n • z, by rwa [← mul_smul]⟩
  · rintro ⟨β, hβ⟩ x y hxy
    obtain ⟨w, hw⟩ := residue_surjective _ (β (residue (n * n) x))
    obtain ⟨h₁, h₂⟩ := hβ x w hw.symm
    refine Eq.trans ?_ (spin_eq_of_residue_eq t (h₁.symm.trans hxy))
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h₂ ⊢
    rw [Nat.cast_mul] at h₂
    exact dvd_trans (dvd_mul_right _ _) h₂

/-- The marked bulk and the minimum energy of each flux classify the pair of
integral spin and positive energy. A fixed matching of flux labels lifts uniquely
to the charge lattice whenever it lifts to the bulk and preserves the minima.
The bulk lift itself need not be unique. -/
theorem IsLevelSpectrum.bulk_classification [Module.Free ℤ L] [Module.Free ℤ M]
    {Q : QuadraticMap ℤ L ℝ} {R : QuadraticMap ℤ M ℝ}
    {f : Residues n L → ℝ} {g : Residues n M → ℝ}
    (h : IsLevelSpectrum n Q (residue n) f) (k : IsLevelSpectrum n R (residue n) g)
    [s.polarBilin.IsPerfPair] [t.polarBilin.IsPerfPair]
    (hs : IsSelfDual Q s) (ht : IsSelfDual R t) (α : Residues n L ≃+ Residues n M) :
    ((∀ a, f a = g (α a)) ∧ ∃ β, IsBulkLift s t α β) ↔
      ∃! e : L ≃+ M, ∀ x, α (residue n x) = residue n (e x) ∧
        Q x = R (e x) ∧ s x = t (e x) := by
  have hn : n ≠ 0 := by have := h.level; omega
  rw [← spin_eq_iff_exists_bulk_isometry hn]
  constructor
  · rintro ⟨hf, hst⟩
    have h' : IsLevelSpectrum n Q (α.toAddMonoidHom.comp (residue n)) g := by
      refine ⟨h.level, h.positive, h.descent, ?_, ?_, ?_⟩
      · intro x
        change α (residue n x) = 0 ↔ _
        rw [← map_zero α, α.injective.eq_iff, h.kernel]
      · intro x
        change g (α (residue n x)) ≤ Q x
        rw [← hf]
        exact h.lower x
      · intro a
        obtain ⟨x, hx, hq⟩ := h.attain (α.symm a)
        refine ⟨x, ?_, ?_⟩
        · change α (residue n x) = a
          rw [hx, α.apply_symm_apply]
        · rw [hq, hf, α.apply_symm_apply]
    choose w hw using k.attain
    refine h'.existsUnique_isometry_of_spin k hs ht (fun a ↦ (t (w a) : ZMod n)) ?_ ?_
    · intro x
      exact hst x _ (hw _).1.symm
    · intro y
      exact spin_eq_of_residue_eq t (hw _).1.symm
  · rintro ⟨e, he, _⟩
    refine ⟨?_, ?_⟩
    · intro a
      obtain ⟨x, hx, hq⟩ := h.attain a
      obtain ⟨y, hy, hr⟩ := k.attain (α a)
      obtain ⟨z, rfl⟩ := e.surjective y
      have hz : residue n z = a := α.injective ((he z).1.trans hy)
      apply le_antisymm
      · rw [← hr, ← (he z).2.1, ← hz]
        exact h.lower z
      · rw [← hq, (he x).2.1, ← hx, (he x).1]
        exact k.lower _
    · intro x y hxy
      rw [(he x).2.2]
      exact spin_eq_of_residue_eq t ((he x).1.symm.trans hxy)

end ChargeSpectrum
