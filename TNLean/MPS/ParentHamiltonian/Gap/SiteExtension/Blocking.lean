/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Realization
public import QICLean.ManyBody.Sites.BlockState
import QICLean.Algebra.Unitary.MatrixGramUnitary

/-!
# Gap transport by blocking and local changes of basis

Blocking or unblocking a general interaction changes neither the
gap nor positivity and contraction of each term. A simultaneous
unitary change on disjoint blocks costs precisely the enlargement
of the term supports to whole blocks. Equal local Gram matrices
suffice to produce the unitaries. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} {T : ι → Finset V} {S : ι → Finset W}

/-- An operator on a set of blocks acts only on their union. -/
theorem reindex_blockConfigEquiv_mem_supportedOperators (f : V → W)
    {D : Finset W} {A : Matrix (Config (blockSystem f X)) (Config (blockSystem f X)) ℂ}
    (hA : A ∈ supportedOperators (blockSystem f X) D) :
    reindex (blockConfigEquiv f X) (blockConfigEquiv f X) A ∈
      supportedOperators X (blockPreimage f D) := by
  obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hA
  rw [reindex_blockConfigEquiv_place]
  exact place_mem_supportedOperators _

namespace Interaction

/-- Group the physical sites into blocks, retaining the term labels. -/
def toBlocks (Φ : Interaction X T) (f : V → W) :
    Interaction (blockSystem f X) (fun i ↦ (T i).image f) where
  term i := reindex (blockConfigEquiv f X).symm (blockConfigEquiv f X).symm (Φ.term i)
  mem i := reindex_blockConfigEquiv_symm_mem_supportedOperators f (Φ.mem i)

/-- Unpack a blocked interaction on the original sites. -/
def ofBlocks (f : V → W) (Ψ : Interaction (blockSystem f X) S) :
    Interaction X (fun i ↦ blockPreimage f (S i)) where
  term i := reindex (blockConfigEquiv f X) (blockConfigEquiv f X) (Ψ.term i)
  mem i := reindex_blockConfigEquiv_mem_supportedOperators f (Ψ.mem i)

namespace RealizesGap

variable [Fintype ι] {E Δ : ℝ} {Φ : Interaction X T} {ψ : Config X → ℂ}

theorem toBlocks (h : Φ.RealizesGap ψ E Δ) (f : V → W) :
    (Φ.toBlocks f).RealizesGap (ψ ∘ blockConfigEquiv f X) E Δ :=
  h.reindex (blockConfigEquiv f X).symm fun _ ↦ rfl

theorem ofBlocks (f : V → W) {Ψ : Interaction (blockSystem f X) S}
    (h : Ψ.RealizesGap (ψ ∘ blockConfigEquiv f X) E Δ) :
    (Interaction.ofBlocks f Ψ).RealizesGap ψ E Δ := by
  have h' := h.reindex (Ψ := Interaction.ofBlocks f Ψ) (blockConfigEquiv f X) fun _ ↦ rfl
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using h'

/-- A single layer of disjoint gates transports a state at no gap cost.
The support assigned to a new term is the union of the blocks meeting
its initial support. Empty blocks are allowed. -/
theorem exists_of_block_isometries [∀ v, Nonempty (X v)]
    (h : Φ.RealizesGap ψ E Δ) (hΔ : 0 < Δ) (f : V → W)
    (U : (i : W) → Matrix (blockSystem f X i) (blockSystem f X i) ℂ)
    (hu : ∀ i, (U i).IsIsometry) {φ : Config X → ℂ}
    (he : piKronecker U *ᵥ (ψ ∘ blockConfigEquiv f X) = φ ∘ blockConfigEquiv f X) :
    ∃ Ψ : Interaction X (fun i ↦ blockPreimage f ((T i).image f)), Ψ.RealizesGap φ E Δ := by
  have h' := (h.toBlocks f).extendSites hΔ hu (fun _ hv ↦ (lt_irrefl _ hv).elim)
  rw [he] at h'
  exact ⟨_, ofBlocks f h'⟩

/-- A layer can be specified by two product maps with equal local
Gram matrices, applied to a common input. This also works for
noninjective maps with arbitrary input dimensions. -/
theorem exists_of_block_gram [∀ v, Nonempty (X v)]
    (h : Φ.RealizesGap ψ E Δ) (hΔ : 0 < Δ) (f : V → W)
    {Y : W → Type*} [∀ i, Fintype (Y i)]
    (A B : (i : W) → Matrix (blockSystem f X i) (Y i) ℂ)
    (he : ∀ i, (B i)ᴴ * B i = (A i)ᴴ * A i) (ξ : Config Y → ℂ) {φ : Config X → ℂ}
    (hA : piKronecker A *ᵥ ξ = ψ ∘ blockConfigEquiv f X)
    (hB : piKronecker B *ᵥ ξ = φ ∘ blockConfigEquiv f X) :
    ∃ Ψ : Interaction X (fun i ↦ blockPreimage f ((T i).image f)), Ψ.RealizesGap φ E Δ := by
  choose U hU using fun i ↦ exists_unitary_mul_eq_of_conjTranspose_mul_eq (B i) (A i) (he i)
  refine h.exists_of_block_isometries hΔ f (fun i ↦ (U i).val) (fun i ↦ (U i).property.1) ?_
  rw [← hA, ← hB, mulVec_mulVec, piKronecker_mul]
  rw [← funext hU]

end RealizesGap

end Interaction

end ManyBody
