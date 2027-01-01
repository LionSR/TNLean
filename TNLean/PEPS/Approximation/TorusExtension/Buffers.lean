/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Segment

/-!
# Two families of buffered half blocks

Split each block at its own midpoint. A band around the start of
a block covers its first half, while a band around the next start
covers its second half. No band reaches the corresponding half of
any other block.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams Function

variable {k n H b c q w d : ℕ} [NeZero k] [NeZero n] [NeZero H]

variable {W : Type} [Fintype W] [DecidableEq W] {ε μ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} {ψ : EuclideanSpace ℂ (W → Fin q)}

variable {g : TorusVertex (k * n) n ↪ W} {l : ℕ}

private theorem outside_others {i j : ZMod k} {t : Finset (ZMod k)}
    {A U : Finset (TorusVertex n n)} (ht : i ∉ t)
    (ha : ∀ v ∈ A, around j c v = (i, v)) :
    let r := grid g
    let f := (Embedding.subtype (· ∈ U)).trans ((around j c).trans r)
    (Finset.univ.map r)ᶜ ∪ t.biUnion (interiors r A) ⊆ (Finset.univ.map f)ᶜ := by
  intro r f w hw
  rw [Finset.mem_compl]
  intro h
  obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp h
  rcases Finset.mem_union.mp hw with h₁ | h₂
  · exact Finset.mem_compl.mp h₁ (Finset.mem_map.mpr ⟨around j c v.val, Finset.mem_univ _, rfl⟩)
  obtain ⟨k, hk, h⟩ := Finset.mem_biUnion.mp h₂
  obtain ⟨u, hu, he⟩ := Finset.mem_map.mp h
  have hh : (k, u) = around j c v.val := r.injective he
  have hu' : u = v.val := congrArg Prod.snd hh
  have hi : k = i := (Prod.mk.inj ((hu' ▸ hh : (k, v.val) = around j c v.val).trans
    (ha v.val (hu' ▸ hu)))).1
  exact ht (hi ▸ hk)

theorem block_buffer (hs : Strips n (k * n) b g Ω ψ ε)
    {A : Finset (TorusVertex n n)} (i j : ZMod k) (t : Finset (ZMod k)) (ht : i ∉ t)
    (hw : l + c + 8 * b ≤ n) (ha : ∀ v ∈ A, around j c v = (i, v))
    (hu : ∀ v ∈ A, v.1.val < c ∨ n - l ≤ v.1.val)
    (hc : ∀ v ∈ A, v.1.val + b ≤ c ∧ b ≤ v.1.val + l ∨
      n - l + b ≤ v.1.val ∧ v.1.val + b ≤ n + c) :
    let r := grid g
    Buffered Ω ψ (interiors r A i)
      ((Finset.univ.map r)ᶜ ∪ t.biUnion (interiors r A)) b ε := by
  intro r
  have h : l + c ≤ n := by omega
  let V := band n n l c h
  let f := Embedding.subtype (· ∈ V.sites)
  let T := Finset.univ.filter fun v : ↥V.sites ↦ v.val ∈ A
  refine ⟨V, f.trans ((around j c).trans r), T, ?_, outside_others ht ha,
    segment_matches hs j hw h, ?_⟩
  · ext w
    rw [Finset.mem_map, interiors, Finset.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' := (Finset.mem_filter.mp hv).2
      exact ⟨v.val, hv', congrArg r (ha v.val hv').symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, mem_band.mpr (hu v hv)⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hv⟩, congrArg r (ha v hv)⟩
  · intro v hv z hz
    exact band_clearance hz (hc v.val (Finset.mem_filter.mp hv).2)

end TNLean.PEPS.TorusExtension
