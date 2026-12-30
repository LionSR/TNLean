/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Conjugacy
public import TNLean.MPS.Examples.LayerRefinement.Counting
import QICLean.Channel.KrausMap.CompletelyPositiveClosure

/-!
# Extending roots through a prescribed first step

Every root of a given order admits the same numbers of further roots,
including zero. This follows by transporting roots by the symmetry between
their powers. Thus the only obstruction at the next step is divisibility
of the multiplicities by the product of the two orders.

## References

* De las Cuevas, Schuch, Pérez-García, Cirac, *Continuum limits of matrix
  product states*, arXiv:1708.00880, Definition 2.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.ReflectionShift

open Refinement

variable {ι : Type*} [Fintype ι]

local notation "Cfg" => (ι → Fin 4)
local notation "Bond" => Fin (4 ^ Fintype.card ι)
local notation "Mat" => Matrix Bond Bond ℂ
local notation "End" => Module.End ℂ Mat
local notation "code" => layerEquiv ι 4

variable {t : ι → ℝ} {p q : ℕ}

private abbrev Roots (F : End) (n : ℕ) := {H : End // IsCPMap H ∧ H ^ n = F}

private theorem cp_conj (e : Mat ≃⋆ₐ[ℂ] Mat) {H : End} (hH : IsCPMap H) :
    IsCPMap (e.toLinearEquiv.conjAlgEquiv ℂ H) := by
  obtain ⟨r, K, h⟩ := hH
  refine ⟨r, fun i ↦ e (K i), fun X ↦ ?_⟩
  change e (H (e.symm X)) = _
  simp only [h, map_sum, map_mul, ← Matrix.star_eq_conjTranspose, map_star,
    StarAlgEquiv.apply_symm_apply]

private noncomputable def rootsEquiv (e : Mat ≃⋆ₐ[ℂ] Mat) {F G : End}
    (h : ∀ X, e (F X) = G (e X)) (q : ℕ) : Roots F q ≃ Roots G q := by
  let c := e.toLinearEquiv.conjAlgEquiv ℂ
  have he : c F = G := by
    ext X : 1
    change e (F (e.symm X)) = _
    rw [h, StarAlgEquiv.apply_symm_apply]
  refine Equiv.subtypeEquiv c.toEquiv fun H ↦ and_congr ⟨cp_conj e, ?_⟩ ?_
  · intro hH
    have hi : IsCPMap (c.symm (c H)) := cp_conj e.symm hH
    rwa [AlgEquiv.symm_apply_apply] at hi
  · change H ^ q = F ↔ c H ^ q = G
    rw [← map_pow, ← he, c.injective.eq_iff]

private noncomputable def powerFibers (E : End) (p q : ℕ) :
    (Σ F : Roots E p, Roots F.val q) ≃ Roots E (p * q) where
  toFun z := ⟨z.2.val, z.2.property.1, by
    rw [mul_comm, pow_mul, z.2.property.2, z.1.property.2]⟩
  invFun H := ⟨⟨H.val ^ q, H.property.1.pow _, by
      rw [← pow_mul, mul_comm q p, H.property.2]⟩,
    H.val, H.property.1, rfl⟩
  left_inv := by
    rintro ⟨⟨F, hF, hf⟩, ⟨H, hH, he⟩⟩
    change H ^ q = F at he
    subst F
    rfl
  right_inv _ := rfl

/-- **Continuation through any prescribed root.** A further root of order
\(q\) exists precisely when the original multiplicities admit order \(pq\). -/
theorem cp_root_extension_iff (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p) (hq : 0 < q)
    {F : End} (hF : IsCPMap F) (h : F ^ p = Kraus.mapLM (stack t)) :
    (∃ H : End, IsCPMap H ∧ H ^ q = F) ↔ ∀ u, p * q ∣ Nat.card {i // t i = u} := by
  constructor
  · rintro ⟨H, hH, rfl⟩
    exact dvd_multiplicity_of_positive_root ht (mul_pos hp hq) hH.isPositiveMap
      (by rw [mul_comm, pow_mul, h])
  · intro hd
    obtain ⟨H, hH, he⟩ := (isPDivisibleChannel_iff ht (mul_pos hp hq)).mpr hd
    obtain ⟨e, he⟩ := cp_roots_conjugate ht hp (hH.cp.pow q)
      (by rw [← pow_mul, mul_comm, ← he]) hF h
    obtain ⟨R, hR⟩ := (rootsEquiv e he q) ⟨H, hH.cp, rfl⟩
    exact ⟨R, hR⟩

/-- The number of extensions of any prescribed root is the ratio of the
counts at orders \(pq\) and \(p\). The latter is positive by hypothesis. -/
theorem card_cp_root_extensions (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p) (hq : 0 < q)
    {F : End} (hF : IsCPMap F) (h : F ^ p = Kraus.mapLM (stack t)) :
    Nat.card {G : End // IsCPMap G ∧ G ^ p = Kraus.mapLM (stack t)} *
      Nat.card {H : End // IsCPMap H ∧ H ^ q = F} =
        Nat.card {H : End // IsCPMap H ∧ H ^ (p * q) = Kraus.mapLM (stack t)} := by
  classical
  let E := Kraus.mapLM (stack t)
  have : Finite (Roots E p) := finite_cp_roots ht hp
  let := Fintype.ofFinite (Roots E p)
  have hf := finite_cp_roots ht (mul_pos hp hq)
  have hq' (G : Roots E p) : Finite (Roots G.val q) :=
    Finite.of_injective (fun H ↦ powerFibers E p q ⟨G, H⟩) (by
      intro H K he
      have hv := congrArg Subtype.val he
      exact Subtype.ext hv)
  rw [← Nat.card_congr (powerFibers E p q), Nat.card_sigma]
  have hc (G : Roots E p) : Nat.card (Roots G.val q) = Nat.card (Roots F q) := by
    obtain ⟨e, he⟩ := cp_roots_conjugate ht hp G.property.1 G.property.2 hF h
    exact Nat.card_congr (rootsEquiv e he q)
  simp only [hc, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  rfl

end MPSTensor.ReflectionShift
