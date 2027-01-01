/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.Increment
public import TNLean.PEPS.Approximation.Tips.LocalSwap
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Norm.MatrixKroneckerContraction

/-!
# Reading the entropy increment in paired-site coordinates
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

theorem paired_increment {Ω : EuclideanSpace ℂ (V → Fin q)} (hΩ : ‖Ω‖ = 1)
    {A X B Y : Finset V} (hB : B ⊆ X) (hX : X ⊆ A) (hY : Disjoint Y A)
    {U : Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ}
    (hu : U ∈ unitaryGroup _ ℂ) (hU : U ∈ supportedOperators (fun _ ↦ Fin (q * q)) (X ∪ Y)ᶜ)
    {δ : ℝ}
    (he : let p := pack V q
          let ψ : (V → Fin (q * q)) → ℂ := fun c ↦ Ω (p.symm c).1 * Ω (p.symm c).2
          ‖WithLp.toLp 2 (U *ᵥ ψ) - WithLp.toLp 2 (exchange q A *ᵥ ψ)‖ ≤ δ) :
    regionMutualInformation Ω X Y - regionMutualInformation Ω B Y ≤
      8 * √δ * Real.log (Real.exp 1 * (q : ℝ) ^ (X \ B).card) := by
  let e := (replicaPairEquiv V (Fin q)).trans
    (siteConfigurationEquiv (X' := fun _ : V ↦ Fin (q * q)) (Equiv.refl V)
      fun _ ↦ finProdFinEquiv)
  let T := reindex e.symm e.symm U
  let Z := (X ∪ Y)ᶜ
  have hs : Disjoint (Z.disjSum Z) ((X ∪ Y).disjSum (∅ : Finset V)) := by
    refine Finset.disjoint_left.mpr ?_
    rintro (x | x) hx hy <;> simp [Z] at hx hy
    grind
  have ht : T ∈ supportedOperators (fun _ ↦ Fin q) (Z.disjSum Z) := by
    apply (reindex_replicaPairEquiv_mem_supportedOperators_iff (A := T)).mp
    have hh := reindex_siteConfigurationEquiv_mem_supportedOperators (Equiv.refl V)
      (X' := fun _ ↦ Fin q × Fin q) (fun _ ↦ finProdFinEquiv.symm) (fun _ ↦ Iff.rfl) hU
    convert hh using 1
    ext x y
    rfl
  refine replica_increment hΩ hB hX hY hs (reindex_mem_unitaryGroup e.symm U hu) ht ?_
  intro Ψ
  change ‖WithLp.toLp 2 (U *ᵥ (Ψ.ofLp ∘ e.symm)) - WithLp.toLp 2
    (reindex e e (replicaSwapOp (Fin q) A) *ᵥ (Ψ.ofLp ∘ e.symm))‖ ≤ δ at he
  rw [reindex_mulVec, ← show reindex e e T = U from (reindex e e).apply_symm_apply U,
    norm_reindex_mulVec_sub] at he
  exact he

end TNLean.PEPS.Approximation.Tips
