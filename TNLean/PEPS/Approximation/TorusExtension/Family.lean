/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.LongStrips
import QICLean.ManyBody.Entropy.RegionConditionalInformation

/-!
# Bounding information for a family of disjoint interiors

Each comparison must leave the purifier and all preceding
interiors outside its buffer. The chain rule then costs only one
information estimate per interior.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams Function

variable {k n H b c q w d : ℕ} [NeZero k] [NeZero n] [NeZero H]

variable {W : Type} [Fintype W] [DecidableEq W] {ε μ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} {ψ : EuclideanSpace ℂ (W → Fin q)}

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {R : ℕ} {D J Δ s : ℝ} {P : Finset W}

/-- Uniform comparison of a family with a purifier. The test
against other members may use any set of preceding sites. -/
theorem family_information (R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {n : ℕ} [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}
      {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
      {ψ : EuclideanSpace ℂ (W → Fin q)} {P : Finset W} {s ε : ℝ} (X : I → Finset W),
      IsTorusGround R J Δ Ω → ‖ψ‖ = 1 → (n : ℝ) ≤ D * s →
      (∀ i (t : Finset I), i ∉ t → Buffered Ω ψ (X i) (P ∪ t.biUnion X) s ε) →
      regionMutualInformation ψ (Finset.univ.biUnion X) P ≤
        Fintype.card I * (C * Real.exp (-(a * s)) +
          12 * √(ε / 2) * (1 + (n : ℝ) ^ 2 * Real.log q)) := by
  obtain ⟨a, C, ha, hC, hi⟩ := transferred_information R hD hq hJ hΔ
  refine ⟨a, C, ha, hC, ?_⟩
  intro n _ Ω I W _ _ _ _ ψ P s ε X hΩ hψ hn hX
  let z := C * Real.exp (-(a * s)) + 12 * √(ε / 2) * (1 + (n : ℝ) ^ 2 * Real.log q)
  have h (i : I) (_ : i ∈ Finset.univ) (t : Finset I) (_ : t ⊆ Finset.univ) (ht : i ∉ t) :
      conditionalMutualInformation (Qudits W q) ψ (X i) P (∅ ∪ t.biUnion X) ≤ z := by
    rw [Finset.empty_union]
    have hb := hX i t ht
    exact (conditionalMutualInformation_le_regionMutualInformation_union (Qudits W q) ψ hψ
      (X i) P _ (hb.disjoint.mono_right Finset.subset_union_right)).trans (hi hΩ hψ hn hb)
  have he := regionMutualInformation_union_biUnion_le_of_conditional
    (Qudits W q) ψ ∅ P X Finset.univ (fun _ ↦ z) h
  have hz : regionMutualInformation ψ ∅ P = 0 := by
    rw [regionMutualInformation, Finset.empty_union, regionEntropy_empty _ ψ hψ, zero_add, sub_self]
  rwa [Finset.empty_union, hz, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he

/-- All copies of a set, in arbitrary ambient coordinates. -/
def interiors (g : I × V ↪ W) (A : Finset V) (i : I) : Finset W :=
  A.map ((slot i).trans g)

omit [Fintype W] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem all_interiors (g : I × V ↪ W) (A : Finset V) :
    Finset.univ.biUnion (interiors g A) = (across I A).map g := by
  ext w
  rw [Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨i, -, h⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h
    exact ⟨(i, v), mem_across.mpr hv, rfl⟩
  · rintro ⟨⟨i, v⟩, hv, rfl⟩
    exact ⟨i, Finset.mem_univ _, Finset.mem_map.mpr ⟨v, mem_across.mp hv, rfl⟩⟩

omit [DecidableEq I] in
theorem complementary_interiors (g : I × V ↪ W) (A : Finset V) :
    (Finset.univ.biUnion (interiors g A) ∪ (Finset.univ.map g)ᶜ)ᶜ =
      Finset.univ.biUnion (interiors g Aᶜ) := by
  classical
  rw [all_interiors, all_interiors, across_compl, Finset.compl_union, compl_compl,
    Finset.inter_comm, ← Finset.sdiff_eq_inter_compl, ← Finset.map_sdiff,
    ← Finset.compl_eq_univ_sdiff]

/-- If each member of either family can be buffered separately,
their common purifier has small entropy. -/
theorem family_entropy (R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {n : ℕ} [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}
      {I V W : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
      [Fintype W] [DecidableEq W]
      {ψ : EuclideanSpace ℂ (W → Fin q)} {s ε : ℝ} (g : I × V ↪ W) (A : Finset V),
      let P := (Finset.univ.map g)ᶜ
      IsTorusGround R J Δ Ω → ‖ψ‖ = 1 → (n : ℝ) ≤ D * s →
      (∀ i (t : Finset I), i ∉ t →
        Buffered Ω ψ (interiors g A i) (P ∪ t.biUnion (interiors g A)) s ε) →
      (∀ i (t : Finset I), i ∉ t →
        Buffered Ω ψ (interiors g Aᶜ i) (P ∪ t.biUnion (interiors g Aᶜ)) s ε) →
      regionEntropy ψ P ≤
        Fintype.card I * (C * Real.exp (-(a * s)) +
          12 * √(ε / 2) * (1 + (n : ℝ) ^ 2 * Real.log q)) := by
  obtain ⟨a, C, ha, hC, hi⟩ := family_information R hD hq hJ hΔ
  refine ⟨a, C, ha, hC, ?_⟩
  intro n _ Ω I V W _ _ _ _ _ _ ψ s ε g A P hΩ hψ hn h₁ h₂
  have hd : Disjoint (Finset.univ.biUnion (interiors g A)) P := by
    rw [all_interiors]
    exact disjoint_compl_right.mono_left (Finset.map_subset_map.mpr (Finset.subset_univ _))
  have he := register_identity ψ hd
  rw [complementary_interiors] at he
  linarith only [he, hi _ hΩ hψ hn h₁, hi _ hΩ hψ hn h₂]

end TNLean.PEPS.TorusExtension
