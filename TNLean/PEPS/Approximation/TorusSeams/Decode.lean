/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.TwoCuts

/-!
# Reading a band through a chart

Decode each site of a band in the larger torus as a physical site.
This transfers the clearance of a physical subset, measured in the
larger torus, to the buffered comparison used for pure extraction.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {m n H b c : ℕ} [NeZero m] [NeZero n] [NeZero H]

open Function

variable {q R : ℕ} {J Δ D ε : ℝ} {W : Type} [Fintype W] [DecidableEq W]
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} {ψ : EuclideanSpace ℂ (W → Fin q)}
  {hm : m ≤ n} {g : TorusVertex m n ↪ W}

omit [NeZero H] in
private theorem decode_aux {i : TorusVertex n H} (hc : c + b ≤ m)
    (hi : i.1.val < c ∨ n - (m - c - b) ≤ i.1.val) :
    ∃ j : TorusVertex m H, (j.1.val < c ∨ c + b ≤ j.1.val) ∧ align hm c j = i := by
  have := i.1.val_lt
  rcases hi with h | h
  · let j : TorusVertex m H := (↑i.1.val, i.2)
    have hj : j.1.val = i.1.val := ZMod.val_natCast_of_lt (by omega)
    refine ⟨j, Or.inl (by omega), Prod.ext (ZMod.val_injective _ ?_) rfl⟩
    rw [align_val, hj, ite_eq_left h]
  · let j : TorusVertex m H := (↑(i.1.val - (n - m)), i.2)
    have hj : j.1.val = i.1.val - (n - m) := ZMod.val_natCast_of_lt (by omega)
    refine ⟨j, Or.inr (by omega), Prod.ext (ZMod.val_injective _ ?_) rfl⟩
    rw [align_val, hj, ite_eq_right (by omega)]
    omega

theorem decode (hm : m ≤ n) (hc : c + b ≤ m) {h : m - c - b + c ≤ n} :
    ∃ f : ↥(band n H (m - c - b) c h).sites ↪ TorusVertex m H,
      (∀ i, (f i).1.val < c ∨ c + b ≤ (f i).1.val) ∧ ∀ i, align hm c (f i) = i.val := by
  choose d hd he using fun i : ↥(band n H (m - c - b) c h).sites ↦
    decode_aux (hm := hm) hc (mem_band.mp i.property)
  exact ⟨⟨d, fun i j hij ↦ Subtype.ext ((he i).symm.trans
    ((congrArg (align hm c) hij).trans (he j)))⟩, hd, he⟩

theorem StripCharts.buffered (hs : StripCharts hm b g Ω ψ ε)
    (hc : 2 * b ≤ c) (hc' : c + 3 * b ≤ m) {X : Finset (TorusVertex m n)}
    (hX : ∀ i ∈ X, i.1.val + b ≤ c ∨ c + 2 * b ≤ i.1.val) :
    Buffered Ω ψ (X.map g) (Finset.univ.map g)ᶜ b ε := by
  have h : m - c - b + c ≤ n := by omega
  let V := band n n (m - c - b) c h
  obtain ⟨f, hf, he⟩ := decode (H := n) hm (h := h) (by omega)
  let T := Finset.univ.filter fun i ↦ f i ∈ X
  refine ⟨V, f.trans g, T, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.map_map]
    apply congrArg (Finset.map g)
    ext i
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      have hv : align hm c i ∈ V.sites := by
        rw [mem_band, align_val]
        have := hX i hi
        split <;> omega
      let j : ↥V.sites := ⟨align hm c i, hv⟩
      have hj : f j = i := (align hm c).injective (he j)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm ▸ hi⟩, hj⟩
  · rw [Finset.compl_subset_compl, ← Finset.map_map]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  · have hm' := hs hc hc' f hf
    rwa [show f.trans (align hm c) = Embedding.subtype (· ∈ V.sites) from Embedding.ext he] at hm'
  · intro i h₁ j h₂
    have hv := hX (f i) (Finset.mem_filter.mp h₁).2
    apply band_clearance h₂
    rw [← he, align_val]
    have := (f i).1.val_lt
    split <;> omega

end TNLean.PEPS.TorusSeams
