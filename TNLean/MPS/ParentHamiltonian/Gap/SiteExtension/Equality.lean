/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Cutoff
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Exact criterion for preservation of a spectral subspace

A level gains vectors precisely when it occurs in a sector with a
nonempty set of inactive sites and positive dimension. Ground-space
preservation together with a gap thus reduces to spectral lower
bounds on all these sectors, with no order assumption on the
individual penalties. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

/-- A Hermitian gap excludes every eigenspace below the upper cutoff
except the ground eigenspace itself. -/
theorem isGapped_iff_no_other_levels {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hh : H.IsHermitian) {E Δ : ℝ} :
    IsGapped H E Δ ↔ groundSpace H E ≠ ⊥ ∧
      ∀ a : ℝ, a < E + Δ → a ≠ E → groundSpace H a = ⊥ := by
  rw [isGapped_iff_eigenvalues hh]
  refine and_congr_right fun _ ↦ ⟨fun h a ha hne ↦ ?_, fun h i ↦ ?_⟩
  · by_contra hn
    obtain ⟨i, rfl⟩ := (groundSpace_ne_bot_iff_exists_eigenvalue hh a).mp hn
    exact ha.not_ge ((h i).resolve_left hne)
  · by_cases he : hh.eigenvalues i = E
    · exact Or.inl he
    right
    exact le_of_not_gt fun ht ↦ (groundSpace_ne_bot_iff_exists_eigenvalue hh _).mpr
      ⟨i, rfl⟩ (h _ ht he)

/-- No levels occur strictly below a threshold if and only if each
eigenvalue reaches that threshold. -/
theorem no_levels_iff {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (a : ℝ) :
    (∀ t : ℝ, t < a → groundSpace H t = ⊥) ↔ ∀ i, a ≤ hH.eigenvalues i := by
  constructor
  · intro h i
    exact le_of_not_gt fun ht ↦ (groundSpace_ne_bot_iff_exists_eigenvalue hH _).mpr
      ⟨i, rfl⟩ (h _ ht)
  · intro h t ht
    by_contra hn
    obtain ⟨i, rfl⟩ := (groundSpace_ne_bot_iff_exists_eigenvalue hH _).mp hn
    exact ht.not_ge (h i)

namespace Interaction

open SiteExtension

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, DecidableEq (X v)]
  [∀ v, DecidableEq (Y v)] {U : (v : V) → Matrix (Y v) (X v) ℂ}
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T}
  {c : ι → ℝ} {b : V → Bool} {E Δ : ℝ}

omit [∀ v, DecidableEq (Y v)] in
private theorem tensor_injective (hU : ∀ v, (U v).IsIsometry) :
    Function.Injective (toEuclideanLin (piKronecker U)) := by
  classical
  have he : (piKronecker U)ᴴ * piKronecker U = 1 := IsIsometry.piKronecker hU
  refine Function.LeftInverse.injective (g := toEuclideanLin (piKronecker U)ᴴ) fun x ↦ ?_
  rw [← toEuclideanLin_mul_apply, he]
  simp

/-- Every old eigenspace embeds into the new one, even for arbitrary
scalar penalties. -/
theorem map_groundSpace_le_extendSites (Φ : Interaction X T) (hU : ∀ v, (U v).IsIsometry)
    (c : ι → ℝ) (E : ℝ) :
    Submodule.map (toEuclideanLin (piKronecker U)) (groundSpace Φ.hamiltonian E) ≤
      groundSpace (Φ.extendSites U c).hamiltonian E := by
  rintro _ ⟨v, hv, rfl⟩
  change v ∈ groundSpace Φ.hamiltonian E at hv
  rw [mem_groundSpace_iff] at hv ⊢
  rw [← toEuclideanLin_mul_apply, hamiltonian_extendSites_mul Φ hU,
    toEuclideanLin_mul_apply, hv, map_smul]

theorem finrank_groundSpace_le_extendSites (Φ : Interaction X T)
    (hU : ∀ v, (U v).IsIsometry) (c : ι → ℝ) (E : ℝ) :
    Module.finrank ℂ (groundSpace Φ.hamiltonian E) ≤
      Module.finrank ℂ (groundSpace (Φ.extendSites U c).hamiltonian E) :=
  (Submodule.equivMapOfInjective _ (tensor_injective hU) _).finrank_eq.le.trans
    (Submodule.finrank_mono (Φ.map_groundSpace_le_extendSites hU c E))

variable [∀ v, Nonempty (X v)]

/-- An eigenspace is exactly the original one in the enlarged basis
if and only if no other nonempty sector contains that level. -/
theorem groundSpace_extendSites_eq_map_iff (hU : ∀ v, (U v).IsIsometry)
    (hh : ∀ i, (Φ.term i).IsHermitian) (c : ι → ℝ) (E : ℝ) :
    groundSpace (Φ.extendSites U c).hamiltonian E =
      Submodule.map (toEuclideanLin (piKronecker U)) (groundSpace Φ.hamiltonian E) ↔
    ∀ b : V → Bool, b ≠ (fun _ ↦ true) → sectorDimension X Y b ≠ 0 →
      groundSpace (Φ.replaceInactive c b).hamiltonian E = ⊥ := by
  have he := finrank_groundSpace_extendSites hU hh c E
  rw [← sum_erase_add _ _ (mem_univ (fun _ : V ↦ true)), sectorDimension_all,
    replaceInactive_all] at he
  have hd := (Submodule.equivMapOfInjective _ (tensor_injective hU)
    (groundSpace Φ.hamiltonian E)).finrank_eq
  have hl := Φ.map_groundSpace_le_extendSites hU c E
  constructor
  · intro hx b hb hs
    rw [hx, ← hd, right_eq_add] at he
    have ht := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp he b
      (mem_erase.mpr ⟨hb, mem_univ _⟩)
    exact Submodule.finrank_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hs)
  · intro h
    rw [sum_eq_zero, zero_add] at he
    · symm
      apply Submodule.eq_of_le_of_finrank_le hl
      rw [← hd, Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Config X)) he]
    · intro b hb
      by_cases hs : sectorDimension X Y b = 0
      · rw [hs, zero_mul]
      rw [h b (mem_erase.mp hb).1 hs, finrank_bot, mul_zero]

/-- Joint preservation of a positive gap and its full ground space
reduces to keeping every new sector above the gap. -/
theorem isGapped_and_eq_map_extendSites_iff (hU : ∀ v, (U v).IsIsometry)
    (hh : ∀ i, (Φ.term i).IsHermitian) (c : ι → ℝ) (hΔ : 0 < Δ) :
    IsGapped (Φ.extendSites U c).hamiltonian E Δ ∧
      groundSpace (Φ.extendSites U c).hamiltonian E =
        Submodule.map (toEuclideanLin (piKronecker U)) (groundSpace Φ.hamiltonian E) ↔
    IsGapped Φ.hamiltonian E Δ ∧
      ∀ b : V → Bool, b ≠ (fun _ ↦ true) → sectorDimension X Y b ≠ 0 →
        ∀ j, E + Δ ≤ (isHermitian_hamiltonian
          (isHermitian_replaceInactive_term hh c b)).eigenvalues j := by
  have hH := isHermitian_hamiltonian hh
  have hK := isHermitian_hamiltonian (isHermitian_extendSites_term hh U c)
  have hincl (t) : groundSpace (Φ.extendSites U c).hamiltonian t = ⊥ →
      groundSpace Φ.hamiltonian t = ⊥ := by
    intro ht
    have h := Φ.finrank_groundSpace_le_extendSites hU c t
    rw [ht, finrank_bot] at h
    exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  rw [isGapped_iff_no_other_levels hH, isGapped_iff_no_other_levels hK]
  constructor
  · rintro ⟨⟨h0, h1⟩, he⟩
    have h2 (a) (ha : a < E + Δ) (hne : a ≠ E) := hincl a (h1 a ha hne)
    refine ⟨⟨fun h ↦ h0 (he.trans (by rw [h, Submodule.map_bot])), h2⟩, ?_⟩
    intro b hb hs
    apply (no_levels_iff _ _).mp
    intro t ht
    apply (groundSpace_extendSites_eq_map_iff hU hh c t).mp _ b hb hs
    by_cases h : t = E
    · exact h ▸ he
    rw [h1 t ht h, h2 t ht h, Submodule.map_bot]
  · rintro ⟨⟨h0, h1⟩, h⟩
    have he (a) (ha : a < E + Δ) := (groundSpace_extendSites_eq_map_iff hU hh c a).mpr
      fun b hb hs ↦ (no_levels_iff _ _).mpr (h b hb hs) a ha
    refine ⟨⟨fun ht ↦ h0 (hincl E ht), fun a ha hne ↦ ?_⟩, he E (by linarith)⟩
    rw [he a ha, h1 a ha hne, Submodule.map_bot]

end Interaction

end ManyBody
