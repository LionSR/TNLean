/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Decode
public import TNLean.PEPS.Approximation.TorusSeams.Average

/-!
# Extracting the shorter physical rectangle

Two chart positions suffice for purity. Each half of the physical
columns has a surrounding band avoiding the unused register, with
a buffer of at least `b` columns. The resulting pure state works in
every chart, including those that cross the join.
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

private theorem physical_complement {V : Type} [Fintype V] [DecidableEq V]
    (g : V ↪ W) (X : Finset V) :
    (X.map g ∪ (Finset.univ.map g)ᶜ)ᶜ = Xᶜ.map g := by
  ext i
  rw [Finset.mem_compl, Finset.mem_union, Finset.mem_compl, not_or, not_not]
  constructor
  · rintro ⟨hn, h⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨j, Finset.mem_compl.mpr fun hj ↦ hn (Finset.mem_map.mpr
      ⟨j, hj, rfl⟩), rfl⟩
  · intro h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp h
    refine ⟨?_, Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    intro hi
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hi
    exact Finset.mem_compl.mp hj (g.injective he ▸ hi)

theorem StripCharts.halves (hs : StripCharts hm b g Ω ψ ε) (hb : 8 * b ≤ m) :
    let P := (Finset.univ.map g)ᶜ
    ∃ X : Finset W, Buffered Ω ψ X P b ε ∧ Buffered Ω ψ (X ∪ P)ᶜ P b ε := by
  intro P
  let X := Finset.univ.filter fun i : TorusVertex m n ↦ i.1.val < m / 2
  refine ⟨X.map g, hs.buffered (c := m - 3 * b) (by omega) (by omega) ?_, ?_⟩
  · intro i h
    have := (Finset.mem_filter.mp h).2
    omega
  · dsimp only [P]
    rw [physical_complement]
    apply hs.buffered (c := 2 * b) le_rfl (by omega)
    intro i h
    simp only [Finset.mem_compl, X, Finset.mem_filter, Finset.mem_univ, true_and] at h
    omega

end TNLean.PEPS.TorusSeams
