/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorGroup.Associator

/-!
# Isometric MPO-intertwining embeddings

An isometric physical embedding that intertwines two families of matrix product operators letter
by letter, with the same bond dimensions and fusion tensors (`IsMPOIntertwiningEmbedding`),
transports normality of the operators (`isMPOIntertwiningEmbedding_isNormal`).

## References
* Garre-Rubio–Lootens–Molnár, arXiv:2203.12563, §5.

The embedding is not in Stephen, arXiv:2404.15883; it is this library's own construction.
-/

@[expose] public section

noncomputable section

open MPOTensor MPOTensor.GroupFamily MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder

namespace ControlledZGauging

/-- Isometric physical embedding `E : Fin d₀ → Fin d` intertwining `(F₀, fd₀)` and `(F, fd)`
letterwise on `im E` with shared virtual bond dimensions and fusion caps, transporting
`FixesMPV`, `ActionData`, and exact `L`-symbols without closed-fusion or closed-action premises
(`arXiv:2203.12563v3`, §5). -/
def IsMPOIntertwiningEmbedding {G : Type} [Group G] {d₀ d : ℕ}
    (F₀ : GroupFamily G (Fin d₀)) (fd₀ : F₀.FusionData)
    (F : GroupFamily G (Fin d)) (fd : F.FusionData) (E : Matrix (Fin d) (Fin d₀) ℂ) : Prop :=
  Eᴴ * E = 1 ∧ ∃ hbd : F.bondDim = F₀.bondDim,
    (∀ g i j, (∑ k : Fin d, E k j • F.tensor g (i, k)) =
      (∑ j' : Fin d₀, E i j' • F₀.tensor g (j', j)).submatrix
        (finCongr (congrFun hbd g)) (finCongr (congrFun hbd g))) ∧
    (∀ g h, fd.V g h = (fd₀.V g h).submatrix (finCongr (congrFun hbd (g * h)))
      (finProdFinEquiv.symm.trans ((Equiv.prodCongr (finCongr (congrFun hbd g))
        (finCongr (congrFun hbd h))).trans finProdFinEquiv)))

/-- An MPO-intertwining embedding transports `Kraus.IsNormal` forward. -/
theorem isMPOIntertwiningEmbedding_isNormal {G : Type} [Group G] {d₀ d : ℕ}
    {F₀ : GroupFamily G (Fin d₀)} {fd₀ : F₀.FusionData} {F : GroupFamily G (Fin d)}
    {fd : F.FusionData} {E : Matrix (Fin d) (Fin d₀) ℂ}
    (hemb : IsMPOIntertwiningEmbedding F₀ fd₀ F fd E) (g : G)
    (hN₀ : Kraus.IsNormal (F₀.tensor g)) : Kraus.IsNormal (F.tensor g) := by
  rcases F with ⟨bd, hbd_pos, T⟩; rcases hemb with ⟨hE, hbd, hT, -⟩
  dsimp only at hbd; subst hbd
  have hT' (i j) : ∑ k, E k j • T g (i, k) = ∑ j', E i j' • F₀.tensor g (j', j) := by
    simpa using hT g i j
  have h1 (i' j : Fin d₀) : F₀.tensor g (i', j) ∈ Kraus.wordSpan (T g) 1 := by
    have hsum : F₀.tensor g (i', j) = ∑ i, ∑ k, (star (E i i') * E k j) • T g (i, k) := by
      simp_rw [mul_smul, ← Finset.smul_sum, hT', Finset.smul_sum, ← mul_smul]
      rw [Finset.sum_comm]
      have hent (j') : (∑ i, star (E i i') * E i j') = if i' = j' then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun hE i') j'
      simp_rw [← Finset.sum_smul, hent, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    rw [hsum]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (by
        simpa [Kraus.evalWord_cons] using Kraus.evalWord_mem_wordSpan (T g) [(i, k)])
  have hmul_span {L : ℕ} {x y : Matrix (Fin (F₀.bondDim g)) (Fin (F₀.bondDim g)) ℂ}
      (hx : x ∈ Kraus.wordSpan (T g) 1) (hy : y ∈ Kraus.wordSpan (T g) L) :
      x * y ∈ Kraus.wordSpan (T g) (L + 1) := by
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨a, rfl⟩
      induction hy using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨b, rfl⟩; rw [← Kraus.evalWord_append]
        simpa [Nat.add_comm] using Kraus.evalWord_mem_wordSpan (T g) (List.ofFn a ++ List.ofFn b)
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [Matrix.mul_add]; exact Submodule.add_mem _ h1 h2
      | smul _ _ _ h1 => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ h1
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [Matrix.add_mul]; exact Submodule.add_mem _ h1 h2
    | smul _ _ _ h1 => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h1
  have hle (L : ℕ) : Kraus.wordSpan (F₀.tensor g) L ≤ Kraus.wordSpan (T g) L := by
    rw [Kraus.wordSpan, Submodule.span_le]; rintro _ ⟨s, rfl⟩
    induction L with
    | zero => exact Kraus.evalWord_mem_wordSpan (T g) []
    | succ L ih =>
      dsimp only; rw [List.ofFn_succ, Kraus.evalWord_cons]
      exact hmul_span (h1 (s 0).1 (s 0).2) (ih fun k ↦ s k.succ)
  obtain ⟨L, hL, hInj⟩ := hN₀
  exact ⟨L, hL, eq_top_iff.mpr (hInj.symm.le.trans (hle L))⟩

end ControlledZGauging
