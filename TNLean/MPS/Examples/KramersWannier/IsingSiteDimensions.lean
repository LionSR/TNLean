/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.KramersWannier.KramersWannierWeakIntegrality
public import TNLean.MPS.Examples.KramersWannier.RegisterExtension
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.WholeSite

/-!
# Exact site dimensions of periodic Ising fusion

The qubit duality can always be tensored with an identity on a second register.
Then the correcting translation only moves the qubit. To translate the entire site,
the extra register must have square dimension. Split it into two equal parts and
apply the inverse half translation with the duality.

## Main results

* `KWExample.isingFusionUpToQCA_iff`: exactly the even dimensions.
* `KWExample.isingFusionUpToTranslation_iff`: exactly twice a square.
-/

@[expose] public section

noncomputable section

open MPTensor MPSTensor MPOTensor
open scoped Matrix

namespace KWExample

variable {m d L : ℕ}

/-- The spectator acts by an inverse half translation for the duality label only. -/
def spectator (m L : ℕ) (a : Fin 3) :
    Matrix (Fin L → Fin (m * m)) (Fin L → Fin (m * m)) ℂ :=
  if a = 2 then (mpo (halfTranslationTensor m) L)ᴴ else 1

private theorem spectator_mul (hL : 0 < L) {a b c : Fin 3}
    (j : Fin (IsingTwist.isingFusion a b c)) :
    spectator m L a * spectator m L b =
      translation (m * m) L (kwShift a b) * spectator m L c := by
  have hpar : ∀ i k t, 0 < IsingTwist.isingFusion i k t →
      (t = 2 ↔ ¬ (i = 2 ↔ k = 2)) := by decide +kernel
  have hc := hpar a b c (Nat.zero_lt_of_lt j.isLt)
  have hs : (mpo (halfTranslationTensor m) L)ᴴ * (mpo (halfTranslationTensor m) L)ᴴ =
      translation (m * m) L (-1) := by
    rw [← Matrix.conjTranspose_mul, halfTranslation_mul_self hL, conjTranspose_translation]
  by_cases ha : a = 2 <;> by_cases hb : b = 2 <;>
    simp [spectator, kwShift, hc, ha, hb, hs]

private theorem spectator_adjoint (hL : 0 < L) (a : Fin 3) :
    (spectator m L a)ᴴ = translation (m * m) L (kwAdjointShift a) * spectator m L a := by
  have hs : translation (m * m) L 1 * (mpo (halfTranslationTensor m) L)ᴴ =
      mpo (halfTranslationTensor m) L := by
    rw [← halfTranslation_mul_self hL, Matrix.mul_assoc,
      (isMPUPos_halfTranslationTensor m).mul_conjTranspose_self hL, Matrix.mul_one]
  by_cases ha : a = 2 <;> simp [spectator, kwAdjointShift, ha, hs]

/-- A specific family of periodic operators on the qubit and two spectator registers.
The admissible representative may have a different bond space from the tensor product. -/
theorem exists_isingFusion_wholeSite (m : ℕ) [NeZero m] :
    ∃ (χ : Fin 3 → ℕ) (O : ∀ a, MPOTensor (2 * (m * m)) (χ a)),
      IsMPOFusionUpToTranslation O IsingTwist.isingFusion 0 id
        (fun a b _ _ => kwShift a b) kwAdjointShift ∧
      ∀ a L, 0 < L → mpo (O a) L = registerProduct (mpo (kwBlock a) L) (spectator m L a) := by
  have h := isMPOFusionUpToTranslation_kw
  have ex (a : Fin 3) :
      ∃ (D : ℕ) (C : MPOTensor (2 * (m * m)) D), C.IsAdmissible ∧
        ∀ L, 0 < L → mpo C L = registerProduct (mpo (kwBlock a) L) (spectator m L a) := by
    by_cases ha : a = 2
    · obtain ⟨D, C, hC, he⟩ := exists_isAdmissible_registerProduct (h.isAdmissible a)
        (isMPUPos_halfTranslationTensor m).physicalAdjointTensor
      refine ⟨D, C, hC, fun L hL => ?_⟩
      rw [he L hL, mpo_physicalAdjointTensor_eq_conjTranspose, spectator, ite_eq_left ha]
    · exact ⟨_, tensorPhysicalId (kwBlock a) _, isAdmissible_tensorPhysicalId (h.isAdmissible a) _,
        fun L _ => by rw [spectator, ite_eq_right ha]; exact mpo_tensorPhysicalId _ _ _⟩
  choose χ O hA hO using ex
  refine ⟨χ, O, ⟨h.isFusionRing, hA, ?_, ?_, ?_⟩, hO⟩
  · intro L hL
    rw [hO 0 L hL, h.mpo_unit L hL, spectator, ite_eq_right (by decide), registerProduct_one]
  · intro a b L hL
    rw [hO a L hL, hO b L hL, registerProduct_mul, h.mpo_mul_mpo a b L hL, registerProduct_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [registerProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [spectator_mul hL j, hO c L hL, ← registerProduct_mul, registerProduct_translation]
  · intro a L hL
    rw [hO a L hL, registerProduct_conjTranspose, h.conjTranspose_mpo a L hL,
      spectator_adjoint hL, ← registerProduct_mul, registerProduct_translation, id, hO a L hL]

/-- **Ising fusion up to whole-site translations** occurs exactly on sites
of dimension twice a square. The correction shifts in the necessity direction
are arbitrary and may depend on the output label and multiplicity. -/
theorem isingFusionUpToTranslation_iff (d : ℕ) [NeZero d] :
    (∃ (χ : Fin 3 → ℕ) (O : ∀ a, MPOTensor d (χ a))
      (s : ∀ a b c, Fin (IsingTwist.isingFusion a b c) → ℤ) (r : Fin 3 → ℤ),
        IsMPOFusionUpToTranslation O IsingTwist.isingFusion 0 id s r) ↔ ∃ m : ℕ, d = 2 * m ^ 2 := by
  constructor
  · rintro ⟨χ, O, s, r, h⟩
    rcases h.isSquare_or_mul_isSquare (a := 2) ⟨0, by decide⟩ sq_perronFrobeniusDim_ising with
      ⟨k, hk⟩ | ⟨k, hk⟩
    · have h1 : 1 < k := by by_contra! hl; interval_cases k <;> contradiction
      nlinarith
    · obtain ⟨m, hm⟩ := Nat.prime_two.dvd_of_dvd_pow (m := k) (n := 2) (by
        rw [sq, ← hk]; exact dvd_mul_right _ _)
      rw [hm] at hk
      exact ⟨m, by nlinarith⟩
  · rintro ⟨m, rfl⟩
    rw [sq]
    have : NeZero m := ⟨fun h0 => NeZero.ne (2 * m ^ 2) (by simp [h0])⟩
    obtain ⟨χ, O, h, -⟩ := exists_isingFusion_wholeSite m
    exact ⟨χ, O, _, _, h⟩

/-- **Ising fusion up to arbitrary quantum cellular automata** occurs
exactly on sites of even dimension. -/
theorem isingFusionUpToQCA_iff (d : ℕ) [NeZero d] :
    (∃ (χ : Fin 3 → ℕ) (O : ∀ a, MPOTensor d (χ a))
      (χU : ∀ a b c, Fin (IsingTwist.isingFusion a b c) → ℕ)
      (U : ∀ a b c j, MPOTensor d (χU a b c j)) (χV : Fin 3 → ℕ)
      (V : ∀ a, MPOTensor d (χV a)),
        IsMPOFusionUpToQCA O IsingTwist.isingFusion 0 id U V) ↔ 2 ∣ d := by
  constructor
  · rintro ⟨_, _, _, _, _, _, h⟩
    exact two_dvd_of_isingFusion h
  · rintro ⟨m, rfl⟩
    have : NeZero m := ⟨fun h0 => NeZero.ne (2 * m) (by simp [h0])⟩
    obtain ⟨_, _, _, _, h, -⟩ := isMPOFusionUpToTranslation_kw.exists_isMPOFusionUpToQCA
    exact ⟨_, _, _, _, _, _, h.tensorPhysicalId m⟩

end KWExample
