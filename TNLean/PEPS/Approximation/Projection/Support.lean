/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Footprint
public import QICLean.ManyBody.Hamiltonian.RectangleInteraction
import QICLean.ManyBody.Sites.BlockState

/-!
# Locality of a folded term

Use QICLean's site blocking followed by a local change of alphabet.
The resulting permutation is exactly the one used to project the
state, including the identification with the integer rectangle.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

namespace Fold

variable {k m q : ℕ} [NeZero m]

private def fibre (v : Point m) : Sheet ≃ ↥(blockPreimage owner {v}) where
  toFun s := ⟨site m (v, s), (mem_blockPreimage_singleton _).mpr (owner_site _ _)⟩
  invFun x := ((site m).symm x.val).2
  left_inv s := congrArg Prod.snd ((site m).symm_apply_apply (v, s))
  right_inv x := by
    have hv : owner x.val = v := (mem_blockPreimage_singleton _).mp x.property
    apply Subtype.ext
    change site m (v, ((site m).symm x.val).2) = x.val
    have he : (v, ((site m).symm x.val).2) = (site m).symm x.val := Prod.ext hv.symm rfl
    rw [he]
    exact (site m).apply_symm_apply _

private noncomputable def alphabet (v : Point m) :
    blockSystem owner (Qudits (Site (2 * m)) q) v ≃ Fin (q ^ 4) :=
  (Equiv.arrowCongr (fibre v).symm (Equiv.refl _)).trans (letter q)

/-- Express a physical torus configuration on the integer rectangle. -/
noncomputable def config (m q : ℕ) [NeZero m] :
    (Site (2 * m) → Fin q) ≃ (↥(rectangularDomain m m) → Fin (q ^ 4)) :=
  (pack m q).trans (rectangleConfigurationEquiv m m (q ^ 4))

private theorem config_eq :
    config m q = (blockConfigEquiv owner (Qudits (Site (2 * m)) q)).symm.trans
      (siteConfigurationEquiv (X' := fun _ ↦ Fin (q ^ 4)) (rectangleSiteEquiv m m) alphabet) := by
  ext σ v
  obtain ⟨p, rfl⟩ := (rectangleSiteEquiv m m).surjective v
  simp only [config, Equiv.trans_apply, rectangleConfigurationEquiv, Equiv.arrowCongr_apply,
    Function.comp_apply, Equiv.symm_apply_apply, Equiv.refl_apply, siteConfigurationEquiv,
    Equiv.piCongr_apply_apply]
  rfl

/-- The pull-through of a local term, with no growth beyond its actual folded image. -/
theorem reindex_supported (hk : 0 < k) (hs : k ≤ 2 * m) (x : Site (2 * m))
    {H : Density (Site (2 * m)) q}
    (hH : H ∈ supportedOperators (Qudits _ q) (Finset.univ.map (window hs x))) :
    reindex (config m q) (config m q) H ∈
      supportedOperators (fun _ ↦ Fin (q ^ 4)) (support hk hs x).val := by
  rw [config_eq]
  have h := reindex_blockConfigEquiv_symm_mem_supportedOperators owner hH
  refine reindex_siteConfigurationEquiv_mem_supportedOperators
    (X' := fun _ ↦ Fin (q ^ 4)) (D' := (support hk hs x).val) (rectangleSiteEquiv m m)
    alphabet (fun v ↦ ?_) h
  exact (Finset.mem_map' (rectangleSiteEquiv m m).toEmbedding).symm

end Fold

end TNLean.PEPS.Approximation.Projection
