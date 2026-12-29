/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Transition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Recovering all columns from a full observation

If `P ∈ S^m` is nonzero of rank `r` and `P S^n` already contains all
maps into the image of `P`, then `S^(m+n+D-r)` is full. Indeed the
column spaces obtained by left multiplication fill the remaining
`D-r` dimensions. Padding the right factor keeps the length exact.

Project refinement of the vector-to-matrix step in arXiv:0909.5347,
`main.tex`, lines 593–682, Lemma 2 and Theorem 1.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {P : End F V} {S : Submodule F (End F V)} {k m n N : ℕ}

omit [Module.Finite F V] in
/-- An invariant nonzero subspace for a normal family is the whole space. -/
theorem eq_top_of_invariant (he : S ^ N = ⊤) {U : Submodule F V} (hu : U ≠ ⊥)
    (h : ∀ X ∈ S, ∀ v ∈ U, X v ∈ U) : U = ⊤ := by
  have hall (l : ℕ) (X : End F V) (hX : X ∈ S ^ l) : ∀ v ∈ U, X v ∈ U := by
    induction l generalizing X with
    | zero =>
      rw [pow_zero, Submodule.one_eq_span_one_set] at hX
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hX
      exact fun v hv ↦ U.smul_mem c hv
    | succ l ih =>
      rw [pow_succ'] at hX
      exact Submodule.mul_induction_on hX (C := fun X ↦ ∀ v ∈ U, X v ∈ U)
        (fun A hA B hB v hv ↦ h A hA _ (ih B hB v hv))
        (fun _ _ ha hb v hv ↦ U.add_mem (ha v hv) (hb v hv))
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F hne
  apply top_unique
  intro v _
  simpa [hf] using hall N (f.smulRight v) (by rw [he]; exact Submodule.mem_top) u hu

private abbrev Prefix (S : Submodule F (End F V)) (k : ℕ) :=
  {X : End F V // ∃ t ≤ k, X ∈ S ^ t}

private def columns (S : Submodule F (End F V)) (P : End F V) (k : ℕ) : Submodule F V :=
  ⨆ X : Prefix S k, range (X.val * P)

omit [Module.Finite F V] in
private lemma range_le_columns (P : End F V) (S : Submodule F (End F V)) (k : ℕ) :
    range P ≤ columns S P k := by
  let X : Prefix S k := ⟨1, 0, Nat.zero_le _, by rw [pow_zero]; exact Submodule.one_le.mp le_rfl⟩
  exact (show range P ≤ range (X.val * P) by simp [X]).trans
    (le_iSup (fun Y : Prefix S k ↦ range (Y.val * P)) X)

omit [Module.Finite F V] in
private lemma columns_mono (P : End F V) (S : Submodule F (End F V)) (k : ℕ) :
    columns S P k ≤ columns S P (k + 1) := by
  apply iSup_le
  rintro ⟨X, t, ht, hX⟩
  exact le_iSup (fun Y : Prefix S (k + 1) ↦ range (Y.val * P))
    ⟨X, t, Nat.le_succ_of_le ht, hX⟩

private lemma columns_eq_top (he : S ^ N = ⊤) (hp : P ≠ 0)
    (hk : finrank F V ≤ finrank F (range P) + k) :
    columns S P k = ⊤ := by
  suffices columns S P k ≠ ⊤ → finrank F (range P) + k ≤ finrank F (columns S P k) by
    by_contra h
    exact (Submodule.finrank_lt h).not_ge (hk.trans (this h))
  clear hk
  induction k with
  | zero => exact fun _ ↦ Submodule.finrank_mono (range_le_columns P S 0)
  | succ k ih =>
    intro hn
    have hm := columns_mono P S k
    have hn' : columns S P k ≠ ⊤ := fun h ↦ hn (top_unique (h ▸ hm))
    have hlt : columns S P k < columns S P (k + 1) := by
      apply lt_of_le_of_ne hm
      intro heq
      apply hn'
      have hne : columns S P k ≠ ⊥ := fun h ↦ hp (range_eq_bot.mp
        (bot_unique ((range_le_columns P S k).trans h.le)))
      apply eq_top_of_invariant he hne
      intro X hX
      suffices columns S P k ≤ (columns S P (k + 1)).comap X by
        exact fun v hv ↦ heq.symm ▸ (show X v ∈ columns S P (k + 1) from this hv)
      apply iSup_le
      rintro ⟨Y, t, ht, hY⟩ _ ⟨v, rfl⟩
      have hxy : X * Y ∈ S ^ (t + 1) := by rw [pow_succ']; exact Submodule.mul_mem_mul hX hY
      exact Submodule.mem_iSup_of_mem (p := fun Z : Prefix S (k + 1) ↦ range (Z.val * P))
        ⟨X * Y, t + 1, Nat.succ_le_succ ht, hxy⟩ ⟨v, rfl⟩
    exact (ih hn').trans_lt (Submodule.finrank_lt_finrank_of_lt hlt)

/-- A full observation of rank `r` costs at most `D-r` more letters
to cover all column directions. -/
theorem full_of_observation (hN : 0 < N) (he : S ^ N = ⊤) (hp : P ≠ 0) (hm : P ∈ S ^ m)
    (hn : (S ^ n).map (postcomp V P) = range (postcomp V P))
    (hk : finrank F V ≤ finrank F (range P) + k) :
    S ^ (m + n + k) = ⊤ := by
  let A := fun X : Prefix S k ↦ (X.val * P : End F V)
  have hu : (⨆ X : Prefix S k, range (postcomp V (A X))) ≤ S ^ (m + n + k) := by
    apply iSup_le
    rintro ⟨X, t, ht, hX⟩ _ ⟨Y, rfl⟩
    obtain ⟨Z, hZ, hy⟩ := (map_pow_add_eq_range P S hN he hn (k - t)).symm ▸
      LinearMap.mem_range_self (postcomp V P) Y
    change X * P * Y ∈ S ^ (m + n + k)
    change P * Z = P * Y at hy
    rw [mul_assoc, ← hy, show m + n + k = t + (m + (n + (k - t))) by omega, pow_add, pow_add]
    exact Submodule.mul_mem_mul hX (Submodule.mul_mem_mul hm hZ)
  apply top_unique
  intro X _
  apply hu
  exact (mem_iSup_range_postcomp_iff A X).mpr ((le_top (a := range X)).trans
    (columns_eq_top he hp hk).ge)

end MPSTensor.WordGrowth
