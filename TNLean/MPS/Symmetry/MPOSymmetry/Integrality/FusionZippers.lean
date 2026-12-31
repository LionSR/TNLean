/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.QCAFusion
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.TwoSidedZipper

/-!
# Two-sided zippers from periodic fusion up to quantum cellular automata

One blocking length works for the whole finite fusion ring. Each target is a
regular representative of the specified corrected channel, including its
multiplicity index. Periodic equality with that channel is part of the conclusion.

## References

Inamura, arXiv:2602.12053v3, Outlook Question 1. This consequence uses the periodic
fusion assumptions of `IsMPOFusionUpToQCA`.
-/

@[expose] public section

open MPTensor Matrix
open scoped Matrix ComplexOrder

namespace MPOTensor

variable {d D : ℕ} [NeZero d]

/-- The end forms obtained from the periodic hypotheses have one localization bound
common to both ends and both orientations. -/
theorem IsRegular.exists_localizedEnds {A : MPOTensor d D} (h : IsRegular A) :
    ∃ (X Y : Matrix (Fin D) (Fin D) ℂ) (k : ℕ),
      ∀ l, k ≤ l → HasFixedEnds A X Y l := by
  obtain ⟨S, hX, hY, -⟩ := h.exists_stringEnds
  obtain ⟨a, ha⟩ := S.left
  obtain ⟨b, hb⟩ := S.right
  obtain ⟨c, hc⟩ := S.left'
  obtain ⟨e, he⟩ := S.right'
  exact ⟨S.X, S.Y, max (max a b) (max c e), fun l hl =>
    ⟨⟨S.posDef_X, S.posDef_Y, fun w v hw => ha w v (by lia), fun w v hw => hb w v (by lia),
      fun w v hw => hc w v (by lia), fun w v hw => he w v (by lia)⟩, hX, hY⟩⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ι → ℕ}
  {O : ∀ a, MPOTensor d (χ a)} {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}
  {χU : ∀ a b c, Fin (N a b c) → ℕ} {U : ∀ a b c j, MPOTensor d (χU a b c j)}
  {χV : ι → ℕ} {V : ∀ a, MPOTensor d (χV a)}

/-- The same block size and input fixed points work for every product. No local
topological identities or zippers are input. The corrected channels are replaced
by regular representatives with the same periodic operators at every length. -/
theorem IsMPOFusionUpToQCA.exists_zippers (h : IsMPOFusionUpToQCA O N e dual U V) :
    ∃ (X Y : ∀ a, Matrix (Fin (χ a)) (Fin (χ a)) ℂ) (k : ℕ), 0 < k ∧
      (∀ a, HasFixedEnds (O a) (X a) (Y a) k) ∧
      ∀ a b, ∃ (δ : ((c : ι) × Fin (N a b c)) → ℕ) (Z : ∀ s, MPOTensor d (δ s)),
        (∀ s, IsRegular (Z s)) ∧
        (∀ s n, 0 < n → mpo (Z s) n = mpo (U a b s.1 s.2) n * mpo (O s.1) n) ∧
        HasZippers (MPOTensor.mulTensor (O a) (O b)) Z Finset.univ
          (productBoundary (X a) (X b)) (productBoundary (Y a) (Y b)) k := by
  choose X Y l hl using fun a => (h.isRegular a).exists_localizedEnds
  let k := Finset.univ.sup l + 1
  have hloc (a) : HasFixedEnds (O a) (X a) (Y a) k :=
    hl a k ((Finset.le_sup (f := l) (Finset.mem_univ a)).trans (Nat.le_succ _))
  refine ⟨X, Y, k, Nat.succ_pos _, hloc, fun a b => ?_⟩
  obtain ⟨δ, Z, hZ, hf⟩ := h.exists_regular_channels a b
  refine ⟨δ, Z, hZ, hf, (hloc a).hasZippers_mul (hloc b) _ Z
    (fun s _ => (hZ s).isAdmissible) fun n hn => ?_⟩
  simp only [h.mpo_mul_mpo a b n hn, hf _ n hn, Fintype.sum_sigma]

end MPOTensor
