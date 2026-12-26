/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GHZ
public import TNLean.MPS.Tensor.GroundSpace.ChainGroundSpace

/-!
# GHZ parent-Hamiltonian local ground space

This file records the two-site ground-space calculation for the GHZ tensor and
the periodic nearest-neighbour chain ground-space equation.

## References

* Fernández-González--Wolf--Sanz--Pérez-García 2012, arXiv:1210.6613,
  Section 3, lines 432--455.
* Cirac--Pérez-García--Schuch--Verstraete 2021, arXiv:2011.12127,
  lines 1194--1196 and line 2205.
-/

@[expose] public section

namespace MPSTensor

/-- The computational two-site vector \(\ket{ab}\) for the physical space
\((\mathbb C^2)^{\otimes 2}\). -/
def twoSiteKet (a b : Fin 2) : NSiteSpace (Fin 2) 2 :=
  Pi.single (fun k : Fin 2 => if k = 0 then a else b) 1

/-- The computational basis vector \(\ket{a}^{\otimes N}\).
This is the constant product vector in the two-fold GHZ degeneracy,
arXiv:2011.12127, line 2205. -/
def constantKet (a : Fin 2) (N : ℕ) : NSiteSpace (Fin 2) N :=
  Pi.single (fun _ : Fin N => a) 1

/-- A vector lies in the span of two coordinate vectors if and only if its other coordinates
vanish. -/
private theorem mem_span_pair_single_iff {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (v : ι → ℂ) :
    v ∈ Submodule.span ℂ ({Pi.single a 1, Pi.single b 1} : Set (ι → ℂ)) ↔
      ∀ s, s ≠ a → s ≠ b → v s = 0 := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨c, d, rfl⟩ s ha hb
    simp [ha, hb]
  · refine fun h => ⟨v a, v b, funext fun s => ?_⟩
    by_cases ha : s = a
    · subst ha; simp [hab]
    by_cases hb : s = b
    · subst hb; simp [ha]
    simp [ha, hb, h s ha hb]

/-- The two-site GHZ space consists of the vectors vanishing on the configurations with two
different letters. This is arXiv:1210.6613, lines 449--455, in coordinates. -/
theorem mem_ghz_groundSpace_two_iff (v : NSiteSpace (Fin 2) 2) :
    v ∈ groundSpace ghzTensor 2 ↔ ∀ s, s 0 ≠ s 1 → v s = 0 := by
  have hmap : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2 → Fin 2),
      groundSpaceMap ghzTensor 2 X s = if s 0 = s 1 then X (s 0) (s 0) else 0 := fun X s => by
    generalize h0 : s 0 = a
    generalize h1 : s 1 = b
    fin_cases a <;> fin_cases b <;>
      simp_all [groundSpaceMap_apply, Kraus.evalWord, Matrix.trace, Matrix.mul_apply,
        Matrix.diagonal_apply]
  constructor
  · rintro ⟨X, rfl⟩ s hs
    rw [hmap, ite_eq_right hs]
  · refine fun h => ⟨Matrix.diagonal fun a => v fun _ => a, funext fun s => ?_⟩
    rw [hmap]
    split_ifs with hs
    · rw [Matrix.diagonal_apply_eq]
      exact congrArg v (funext (Fin.forall_fin_two.2 ⟨rfl, hs⟩))
    · exact (h s hs).symm

/-- The local parent-space equation for the GHZ tensor is
\[
  \mathcal G_2(A_{\mathrm{GHZ}})
  =
  \operatorname{span}_{\mathbb C}\{\ket{00},\ket{11}\}.
\]
This is arXiv:1210.6613, lines 449--455. -/
theorem ghz_groundSpace_two_eq_span :
    groundSpace ghzTensor 2 =
      Submodule.span ℂ
        ({twoSiteKet 0 0, twoSiteKet 1 1} : Set (NSiteSpace (Fin 2) 2)) := by
  ext v
  have h00 : (twoSiteKet 0 0 : NSiteSpace (Fin 2) 2) = Pi.single (fun _ => 0) 1 := by
    simp [twoSiteKet]
  have h11 : (twoSiteKet 1 1 : NSiteSpace (Fin 2) 2) = Pi.single (fun _ => 1) 1 := by
    simp [twoSiteKet]
  rw [mem_ghz_groundSpace_two_iff, h00, h11, mem_span_pair_single_iff (by decide)]
  refine forall_congr' fun s => ?_
  rw [← and_imp]
  refine imp_congr_left ?_
  revert s
  decide

/-- The nearest-neighbour cyclic GHZ constraints: a vector satisfies them if and only if it
vanishes on every configuration with two different neighbouring letters. -/
private theorem mem_ghz_chainGroundSpace_two_iff {N : ℕ} (hN : 2 ≤ N) (ψ : NSiteSpace (Fin 2) N) :
    ψ ∈ chainGroundSpace ghzTensor 2 N ↔
      ∀ (σ : Fin N → Fin 2) (i : Fin N), σ i ≠ σ (cyclicForwardSite i 1) → ψ σ = 0 := by
  have hstart : ∀ (i : Fin N) (σ : Fin N → Fin 2), extractWindow 2 i σ 0 = σ i := fun i σ => by
    simp [extractWindow, Nat.mod_eq_of_lt i.isLt]
  have hnext : ∀ (i : Fin N) (σ : Fin N → Fin 2),
      extractWindow 2 i σ 1 = σ (cyclicForwardSite i 1) := fun i σ => rfl
  rw [chainGroundSpace, ite_eq_left hN]
  simp only [Submodule.mem_iInf, Submodule.mem_comap, mem_ghz_groundSpace_two_iff,
    cyclicRestrictₗ_apply]
  constructor
  · intro h σ i hσ
    have := h i σ (extractWindow 2 i σ) (by rwa [hstart, hnext])
    rwa [replaceWindow_extractWindow] at this
  · intro h i τ s hs
    refine h _ i ?_
    rwa [← hstart i (replaceWindow 2 i τ s), ← hnext i (replaceWindow 2 i τ s),
      extractWindow_replaceWindow 2 hN]

/-- The periodic nearest-neighbour GHZ constraints have exactly the two constant
configuration vectors as their common kernel:
\[
  \mathcal G_{N,2}(A_{\mathrm{GHZ}})
  =
  \operatorname{span}_{\mathbb C}
    \{\ket{0}^{\otimes N},\ket{1}^{\otimes N}\}.
\]
This is the cyclic-window form of the two-fold degeneracy in
arXiv:2011.12127, line 2205. -/
theorem ghz_chainGroundSpace_two_eq_constant_span {N : ℕ} (hN : 2 ≤ N) :
    chainGroundSpace ghzTensor 2 N =
      Submodule.span ℂ
        ({constantKet 0 N, constantKet 1 N} : Set (NSiteSpace (Fin 2) N)) := by
  ext ψ
  rw [mem_ghz_chainGroundSpace_two_iff hN, constantKet, constantKet, mem_span_pair_single_iff
    fun h => zero_ne_one (congrFun h ⟨0, by omega⟩)]
  constructor
  · intro h σ h0 h1
    by_contra hψ
    have hadj : ∀ i, σ (cyclicForwardSite i 1) = σ i := fun i => by
      by_contra hi
      exact hψ (h σ i (Ne.symm hi))
    have hN0 : 0 < N := by omega
    have hconst : ∀ (n : ℕ) (hn : n < N), σ ⟨n, hn⟩ = σ ⟨0, hN0⟩ := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro hn
        rw [← ih (by omega), ← hadj ⟨n, by omega⟩]
        exact congrArg σ (Fin.ext (by simp [cyclicForwardSite, Nat.mod_eq_of_lt hn]))
    generalize σ ⟨0, hN0⟩ = a at hconst
    fin_cases a
    · exact h0 (funext fun k => hconst k k.isLt)
    · exact h1 (funext fun k => hconst k k.isLt)
  · rintro h σ i hi
    exact h σ (fun h0 => hi (by rw [h0])) fun h1 => hi (by rw [h1])

/-- Each vector \(\ket{a}^{\otimes N}\) satisfies all GHZ two-site cyclic
constraints. -/
theorem constantKet_mem_ghz_chainGroundSpace {N : ℕ} (hN : 2 ≤ N) (a : Fin 2) :
    constantKet a N ∈ chainGroundSpace ghzTensor 2 N := by
  rw [ghz_chainGroundSpace_two_eq_constant_span hN]
  fin_cases a <;> exact Submodule.subset_span (by simp)

end MPSTensor
