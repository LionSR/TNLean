/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.ChainGroundSpace

/-!
# Cyclic translation of periodic-chain states

This file records covariance of cyclic-window restrictions under translation of
the sites of a periodic chain. It supplies the change of cut used in the
periodic boundary comparison of arXiv:quant-ph/0608197, Theorem 12, proof lines
1276--1289 and 1454--1456.
-/

@[expose] public section

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Translate a periodic-chain configuration clockwise by `s` sites. -/
def cyclicTranslateCfg {N : ℕ} (s : Fin N) (σ : Fin N → α) : Fin N → α :=
  fun k ↦ σ (k + s)

/-- Cyclic translation of a periodic-chain state. -/
def cyclicTranslateState {N : ℕ} (s : Fin N) :
    NSiteSpace α N →ₗ[ℂ] NSiteSpace α N where
  toFun ψ σ := ψ (cyclicTranslateCfg s σ)
  map_add' _ _ := by
    ext
    simp
  map_smul' _ _ := by
    ext
    simp

private theorem cyclic_offset_translate {N : ℕ} (k i s : Fin N) :
    (((k + s).val + N - i.val) % N) =
      ((k.val + N - (i - s).val) % N) := by
  let : NeZero N := ⟨(Fin.pos k).ne'⟩
  have hsub : ∀ a b : Fin N, ((a.val + N - b.val) % N) = (a - b).val := by
    intro a b
    rw [Fin.val_sub]
    congr 1
    omega
  rw [hsub, hsub]
  have hFin : k + s - i = k - (i - s) := by
    abel
  exact congrArg Fin.val hFin

omit [DecidableEq α] [Fintype α] in
/-- Translating a filled cyclic window translates its starting site and its
outside configuration, while leaving the ordered local word unchanged. -/
private theorem cyclicTranslateCfg_replaceWindow {N L : ℕ}
    (s i : Fin N) (ω : Fin L → α) (τ : Fin N → α) :
    cyclicTranslateCfg s (replaceWindow L i τ ω) =
      replaceWindow L (i - s) (cyclicTranslateCfg s τ) ω := by
  funext k
  simp only [cyclicTranslateCfg, replaceWindow]
  rw [cyclic_offset_translate k i s]

omit [DecidableEq α] [Fintype α] in
/-- A cyclic window covering the whole ring reads its word cyclically translated
by the negated starting site; the exterior configuration plays no role. -/
theorem replaceWindow_full_eq_cyclicTranslateCfg_neg {R : ℕ} (hR : 0 < R)
    (i : Fin R) (ω τ : Fin R → α) :
    replaceWindow R i τ ω = cyclicTranslateCfg (-i) ω := by
  let _ : NeZero R := ⟨hR.ne'⟩
  funext k
  change (if h : (k.val + R - i.val) % R < R then
    ω ⟨(k.val + R - i.val) % R, h⟩ else τ k) = ω (k + -i)
  rw [dite_eq_left (Nat.mod_lt _ hR)]
  congr 1
  apply Fin.ext
  have hi := i.isLt
  rw [← sub_eq_add_neg, Fin.val_sub, Fin.val_mk]
  congr 1
  omega

omit [DecidableEq α] [Fintype α] in
/-- A cyclic restriction of a translated state is the restriction of the
original state at the translated starting site. -/
theorem cyclicRestrictₗ_cyclicTranslateState {N L : ℕ}
    (s i : Fin N) (τ : Fin N → α) (ψ : NSiteSpace α N) :
    cyclicRestrictₗ L i τ (cyclicTranslateState s ψ) =
      cyclicRestrictₗ L (i - s) (cyclicTranslateCfg s τ) ψ := by
  ext ω
  simp only [cyclicRestrictₗ_apply, cyclicTranslateState]
  change ψ (cyclicTranslateCfg s (replaceWindow L i τ ω)) = _
  rw [cyclicTranslateCfg_replaceWindow]

omit [DecidableEq α] [Fintype α] in
/-- Successive cyclic translations add their offsets. -/
theorem cyclicTranslateState_add {N : ℕ} (s t : Fin N) (ψ : NSiteSpace α N) :
    cyclicTranslateState s (cyclicTranslateState t ψ) =
      cyclicTranslateState (s + t) ψ := by
  ext σ
  change ψ (cyclicTranslateCfg t (cyclicTranslateCfg s σ)) =
    ψ (cyclicTranslateCfg (s + t) σ)
  congr 1
  funext k
  simp only [cyclicTranslateCfg]
  rw [add_assoc, add_comm t s]

omit [DecidableEq α] [Fintype α] in
/-- The periodic chain ground space is invariant under cyclic translation of
the physical sites. -/
theorem cyclicTranslateState_mem_chainGroundSpace (A : MPTensor α (Fin D))
    {L N : ℕ} (hLN : L ≤ N) (s : Fin N)
    {ψ : NSiteSpace α N} (hψ : ψ ∈ chainGroundSpace A L N) :
    cyclicTranslateState s ψ ∈ chainGroundSpace A L N := by
  rw [chainGroundSpace, ite_eq_left hLN] at hψ ⊢
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψ ⊢
  intro i τ
  rw [cyclicRestrictₗ_cyclicTranslateState s i τ ψ]
  exact hψ (i - s) (cyclicTranslateCfg s τ)

/-! ### Translation across a specified cut -/

omit [DecidableEq α] [Fintype α] in
/-- Translation by the length of the first word exchanges the two words in a
concatenated periodic configuration. -/
theorem cyclicTranslateCfg_fin_append {K S : ℕ} (hS : 0 < S)
    (β : Fin K → α) (ω : Fin S → α) :
    cyclicTranslateCfg (⟨K, by omega⟩ : Fin (K + S)) (Fin.append β ω) =
      (Fin.append ω β) ∘ Fin.cast (Nat.add_comm K S) := by
  funext k
  by_cases hk : k.val < S
  · have hsite :
        k + (⟨K, by omega⟩ : Fin (K + S)) =
          Fin.natAdd K (⟨k.val, hk⟩ : Fin S) := by
      apply Fin.ext
      simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : k.val + K < K + S)]
      omega
    have hcast :
        Fin.cast (Nat.add_comm K S) k =
          Fin.castAdd K (⟨k.val, hk⟩ : Fin S) := by
      apply Fin.ext
      rfl
    rw [cyclicTranslateCfg, hsite, Fin.append_right, Function.comp_apply,
      hcast, Fin.append_left]
  · have hkS : S ≤ k.val := by omega
    have hkK : k.val - S < K := by omega
    have hsite :
        k + (⟨K, by omega⟩ : Fin (K + S)) =
          Fin.castAdd S (⟨k.val - S, hkK⟩ : Fin K) := by
      apply Fin.ext
      change (k.val + K) % (K + S) = k.val - S
      have hsum : k.val + K = K + S + (k.val - S) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k.val - S < K + S)]
    have hcast :
        Fin.cast (Nat.add_comm K S) k =
          Fin.natAdd S (⟨k.val - S, hkK⟩ : Fin K) := by
      apply Fin.ext
      simp
      omega
    rw [cyclicTranslateCfg, hsite, Fin.append_left, Function.comp_apply,
      hcast, Fin.append_right]

end MPSTensor
