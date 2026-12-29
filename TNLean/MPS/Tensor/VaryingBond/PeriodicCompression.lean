/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.VaryingBond.VaryingBondOBC
import TNLean.MPS.Tensor.Words.CyclicTraceForcedBond

/-!
# A cyclic construction using the sum of the bond dimensions

In the site-independent construction of PGVWC07, arXiv:quant-ph/0608197,
Theorem 3, lines 620--649, each block has as many coordinates as the largest
bond. A closed path using an extra coordinate has weight zero. Removing those
coordinates gives one site-independent tensor of bond dimension equal to the
sum of the actual incoming bond dimensions.
-/

@[expose] public section

open MPTensor
open scoped Matrix BigOperators

variable {d D K N : ℕ}

/-- Removing bond coordinates with identically zero rows from every letter preserves
all periodic vectors of positive length. No condition on the columns is needed. -/
theorem MPSTensor.mpv_submatrix_of_zero_rows (A : MPSTensor d D)
    (f : Fin K → Fin D) (hf : Function.Injective f)
    (hz : ∀ i x, x ∉ Set.range f → ∀ y, A i x y = 0)
    [NeZero N] (σ : Fin N → Fin d) :
    mpv (fun i ↦ (A i).submatrix f f) σ = mpv A σ := by
  classical
  rw [mpv_eq_sum_cyclic, mpv_eq_sum_cyclic]
  refine Fintype.sum_of_injective (fun g ↦ f ∘ g) ?_ _ _ (fun g hg ↦ ?_) (fun _ ↦ rfl)
  · exact fun g k h ↦ funext fun i ↦ hf (congrFun h i)
  · obtain ⟨i, hi⟩ : ∃ i, g i ∉ Set.range f := by
      by_contra! h
      choose k hk using h
      exact hg ⟨k, funext hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hz _ _ hi _)

namespace OBCChainTensor

/-- A cyclically invariant open chain of positive length admits a periodic
site-independent representation on the direct sum of its incoming bonds.
This refines the `ND` bound of PGVWC07, Theorem 3. -/
theorem exists_site_independent_tensor_sum_bondDim (A : OBCChainTensor d D N) [NeZero N]
    (hTI : A.IsTranslationInvariantState) :
    ∃ B : MPSTensor d (∑ k : Fin N, A.bondDim k.castSucc),
      ∀ σ : Fin N → Fin d, mpv B σ = A.coeff σ := by
  classical
  let r := fun k : Fin N ↦ A.bondDim k.castSucc
  let e := finSigmaFinEquiv (n := r)
  let g : (Σ k, Fin (r k)) → Fin D × Fin N := fun p ↦
    (Fin.castLE (A.bondDim_le p.1.castSucc) p.2, p.1)
  have hg : Function.Injective g := by
    rintro ⟨k, x⟩ ⟨l, y⟩ he
    obtain rfl : k = l := congrArg Prod.snd he
    have hxy : x = y := Fin.ext (congrArg (fun p ↦ p.1.val) he)
    rw [hxy]
  let E := MPSChainTensor.cyclicBlockFinEquiv (D := D) (N := N)
  let f := E ∘ g ∘ e.symm
  have hf : Function.Injective f := E.injective.comp (hg.comp e.symm.injective)
  let T := MPSChainTensor.cyclicBlockTensor A.zeroPad
  have hz (i x) (hx : x ∉ Set.range f) (y) : T i x y = 0 := by
    obtain ⟨⟨a, k⟩, rfl⟩ := E.surjective x
    have ha : ¬a.val < r k := by
      intro h
      apply hx
      refine ⟨e ⟨k, ⟨a, h⟩⟩, ?_⟩
      simp only [f, Function.comp_apply, Equiv.symm_apply_apply]
      rfl
    change (MPSChainTensor.cyclicBlockNormalization N •
      Matrix.reindex E E (MPSChainTensor.cyclicBlockMatrix A.zeroPad i)) (E (a, k)) y = 0
    rw [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, E.symm_apply_apply,
      MPSChainTensor.cyclicBlockMatrix, Matrix.mul_apply]
    suffices ∀ z : Fin D × Fin N, Matrix.blockDiagonal (fun l ↦ A.zeroPad l i) (a, k) z = 0 by
      simp [this]
    intro z
    rw [Matrix.blockDiagonal_apply]
    split
    · exact Matrix.zeroPad_apply_eq_zero _ (fun h ↦ ha h.1)
    · rfl
  exact ⟨fun i ↦ (T i).submatrix f f, fun σ ↦
    (MPSTensor.mpv_submatrix_of_zero_rows T f hf hz σ).trans
      (A.pgvwc07_site_independent_matrices hTI σ)⟩

end OBCChainTensor
