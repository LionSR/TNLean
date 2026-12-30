/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.WordModule.WordModule
public import QICLean.Kraus.Blocking
public import Mathlib.RingTheory.SimpleModule.Basic
import TNLean.MPS.FundamentalTheorem.WordModule.GaugeWordModule
import Mathlib.RingTheory.Artinian.Module

/-!
# Complete reducibility survives blocking

Write \(T(U)=\sum_i A_i U\) for the one-step image of a subspace.
A minimal nonzero invariant subspace for \(T^p\) is carried by \(T\)
to another such subspace if the letters have no common kernel. Going
the remaining \(p-1\) steps proves minimality. Hence the sum of the
minimal subspaces is invariant under the original letters. Any
invariant complement would itself contain a minimal subspace for
\(T^p\), so the sum is the whole bond space.

This proves the part of the prescribed blocking argument that only
needs complete reducibility. No normalization or spectrum is involved.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Lemma on arbitrary blocking,
  lines 432--456.
-/

@[expose] public section

open MPTensor Matrix

namespace MPSTensor

open WordAlgebra

variable {α : Type*} {D p : ℕ}

local notation "Vec" => (Fin D → ℂ)
local notation "Space" => Submodule ℂ Vec

namespace Blocking

variable (A : MPTensor α (Fin D))

private noncomputable def step (U : Space) : Space :=
  ⨆ i, U.map (Matrix.mulVecLin (A i))

private theorem step_le {U V : Space} :
    step A U ≤ V ↔ ∀ i, ∀ x ∈ U, A i *ᵥ x ∈ V := by
  simp only [step, iSup_le_iff, Submodule.map_le_iff_le_comap]
  exact ⟨fun h i x hx ↦ h i hx, fun h i x hx ↦ h i x hx⟩

private theorem step_mono : Monotone (step A) :=
  fun _ _ h ↦ iSup_mono fun _ ↦ Submodule.map_mono h

private theorem step_block (n : ℕ) (U : Space) :
    step (Kraus.block A n) U = (step A)^[n] U := by
  induction n with
  | zero =>
    simp only [step, Kraus.block_apply, List.ofFn_zero, Kraus.evalWord_nil, mulVecLin_one,
      Submodule.map_id, ciSup_const, Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    unfold step
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).iSup_comp, iSup_prod]
    simp only [Fin.consEquiv_apply, Kraus.block_apply, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ, Kraus.evalWord_cons, Submodule.map_iSup, Submodule.map_comp,
      Matrix.mulVecLin_mul]

private theorem step_ne_bot (hA : ∀ x : Vec, (∀ i, A i *ᵥ x = 0) → x = 0)
    {U : Space} (hU : U ≠ ⊥) (n : ℕ) : (step A)^[n] U ≠ ⊥ := by
  induction n with
  | zero => exact hU
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro he
    apply ih
    refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ hA x fun i ↦ ?_
    exact (step_le A).mp he.le i x hx

local notation "Words" => Submodule (WordAlgebra α) A.WordModule

private noncomputable def space (N : Words) : Space :=
  (N.restrictScalars ℂ).map (WordModule.toVec A).toLinearMap

private theorem space_le {N M : Words} : space A N ≤ space A M ↔ N ≤ M := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, he⟩ := h (show WordModule.toVec A x ∈ space A N from ⟨x, hx, rfl⟩)
    exact (WordModule.toVec A).injective he ▸ (show y ∈ M from hy)
  · intro h
    exact Submodule.map_mono (show N.restrictScalars ℂ ≤ M.restrictScalars ℂ from h)

private theorem space_injective : Function.Injective (space A) :=
  fun _ _ h ↦ ((space_le A).mp h.le).antisymm ((space_le A).mp h.ge)

private theorem space_bot : space A ⊥ = ⊥ := by
  rw [space, Submodule.restrictScalars_bot, Submodule.map_bot]

private theorem step_space (N : Words) : step A (space A N) ≤ space A N := by
  rw [step_le]
  rintro i _ ⟨x, hx, rfl⟩
  exact ⟨(ofWord [i] : WordAlgebra α) • x, N.smul_mem _ hx, asModuleEquiv_letter_smul _ _ _⟩

private theorem exists_space (U : Space) (h : step A U ≤ U) : ∃ N : Words, space A N = U := by
  let N : Words := submoduleOfLetterInvariant (U.comap (WordModule.toVec A).toLinearMap)
    fun i x hx ↦ by
      change A.wordRep.asModuleEquiv ((ofWord [i] : WordAlgebra α) • x) ∈ U
      rw [asModuleEquiv_letter_smul]
      exact (step_le A).mp h i _ hx
  refine ⟨N, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · intro y hy
    refine ⟨(WordModule.toVec A).symm y, ?_, (WordModule.toVec A).apply_symm_apply y⟩
    change WordModule.toVec A ((WordModule.toVec A).symm y) ∈ U
    simpa

private theorem space_ne {N : Words} (hN : N ≠ ⊥) : space A N ≠ ⊥ :=
  fun he ↦ hN (space_injective A (he.trans (space_bot A).symm))

private theorem space_iSup {κ : Sort*} (N : κ → Words) :
    space A (⨆ k, N k) = ⨆ k, space A (N k) := by
  simp only [space, Submodule.restrictScalars_iSup, Submodule.map_iSup]

private theorem step_iSup {κ : Sort*} (U : κ → Space) :
    step A (⨆ k, U k) = ⨆ k, step A (U k) := by
  simp only [step, Submodule.map_iSup]
  exact iSup_comm

private theorem iterate_invariant {U : Space} (hU : (step A)^[p] U ≤ U) (n : ℕ) :
    (step A)^[p] ((step A)^[n] U) ≤ (step A)^[n] U := by
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
  exact ((step_mono A).iterate n) hU

local notation "B" => Kraus.block A p
local notation "Blocked" => Submodule (WordAlgebra (Fin p → α)) (WordModule B)

private theorem iterate_space (N : Blocked) (n : ℕ) :
    ∃ M : Blocked, space B M = (step A)^[n] (space B N) := by
  apply exists_space
  rw [step_block]
  exact iterate_invariant A (by rw [← step_block]; exact step_space _ _) n

private theorem step_atom (hp : 0 < p) (hA : ∀ x : Vec, (∀ i, A i *ᵥ x = 0) → x = 0)
    (N : Blocked) (hN : IsAtom N) :
    ∃ M : Blocked, IsAtom M ∧ space B M = step A (space B N) := by
  obtain ⟨M, hM⟩ := iterate_space A N 1
  change space B M = step A (space B N) at hM
  refine ⟨M, ⟨?_, ?_⟩, hM⟩
  · intro h
    subst M
    exact step_ne_bot A hA (space_ne _ hN.ne_bot) 1 (hM.symm.trans (space_bot _))
  · intro L hL
    by_contra hne
    obtain ⟨K, hK⟩ := iterate_space A L (p - 1)
    have hKN : K ≤ N := by
      rw [← space_le, hK]
      apply (((step_mono A).iterate (p - 1)) ((space_le B).mpr hL.le)).trans
      rw [hM, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp,
        ← step_block]
      exact step_space _ _
    have hn : K ≠ ⊥ := fun h ↦
      step_ne_bot A hA (space_ne _ hne) (p - 1) (hK.symm.trans (by rw [h, space_bot]))
    rw [(hN.le_iff_eq hn).mp hKN] at hK
    apply hL.not_ge
    rw [← space_le, hM, hK, ← Function.iterate_succ_apply' (step A), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hp, ← step_block]
    exact step_space _ _

private theorem socle_invariant (hp : 0 < p) (hA : ∀ x : Vec, (∀ i, A i *ᵥ x = 0) → x = 0) :
    let S := sSup {N : Blocked | IsAtom N}
    step A (space B S) ≤ space B S := by
  dsimp only
  simp only [sSup_eq_iSup, space_iSup, step_iSup, Set.mem_ofPred_eq]
  refine iSup_le fun N ↦ iSup_le fun hN ↦ ?_
  obtain ⟨M, hM, he⟩ := step_atom A hp hA N hN
  rw [← he]
  exact le_iSup₂_of_le M hM le_rfl

private theorem exists_blocked_of_submodule (N : Words) :
    ∃ M : Blocked, space B M = space A N := by
  apply exists_space
  rw [step_block]
  induction p with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ((step_mono A) ih).trans (step_space A N)

private theorem space_top : space A ⊤ = ⊤ := by
  rw [space, Submodule.restrictScalars_top, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (WordModule.toVec A).surjective

/-- Blocking a completely reducible tensor whose letters have trivial
common kernel leaves its word module completely reducible. -/
theorem _root_.MPSTensor.isSemisimpleModule_block
    (h : IsSemisimpleModule (WordAlgebra α) A.WordModule)
    (hA : ∀ x : Vec, (∀ i, A i *ᵥ x = 0) → x = 0) (hp : 0 < p) :
    IsSemisimpleModule (WordAlgebra (Fin p → α)) (WordModule B) := by
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  simp_rw [isSimpleModule_iff_isAtom]
  let S := sSup {N : Blocked | IsAtom N}
  obtain ⟨N, hN⟩ := exists_space A (space B S) (socle_invariant A hp hA)
  obtain ⟨P, hP⟩ := exists_isCompl N
  obtain ⟨Q, hQ⟩ := exists_blocked_of_submodule A (p := p) P
  have hbot : P = ⊥ := by
    have : IsArtinian (WordAlgebra (Fin p → α)) (WordModule B) :=
      isArtinian_of_tower ℂ (isArtinian_of_linearEquiv (WordModule.toVec B).symm)
    rcases eq_bot_or_exists_atom_le Q with hq | ⟨U, hu, hU⟩
    · apply space_injective A
      rw [← hQ, hq, space_bot, space_bot]
    · have hS : U ≤ S := le_sSup hu
      have h₁ := (space_le B).mpr hS
      have h₂ := (space_le B).mpr hU
      rw [← hN] at h₁
      rw [hQ] at h₂
      obtain ⟨x, hx, hx0⟩ := (space B U).ne_bot_iff.mp (space_ne _ hu.ne_bot)
      obtain ⟨v, hv, rfl⟩ := h₁ hx
      obtain ⟨w, hw, he⟩ := h₂ hx
      have hw' : v ∈ P := (WordModule.toVec A).injective he ▸ (show w ∈ P from hw)
      have hv' : v ∈ N ⊓ P := ⟨hv, hw'⟩
      rw [hP.inf_eq_bot, Submodule.mem_bot] at hv'
      exact (hx0 (by rw [hv', map_zero])).elim
  have htop := hP.sup_eq_top
  rw [hbot, sup_bot_eq] at htop
  apply space_injective B
  rw [← hN, htop, space_top, space_top]

end Blocking

end MPSTensor
