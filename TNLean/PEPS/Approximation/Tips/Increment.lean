/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.SwapEntropy
import QICLean.ManyBody.Entropy.MutualInformationPerturbation
import QICLean.Analysis.TraceNorm.PureStateTraceDistance
import QICLean.Spectral.Gap.DoubledSystemGap
import QICLean.Algebra.Matrix.MatrixAux

/-!
# A dimension bound for just the new sites

For an old core `B ⊆ X`, the reset controls the increase of
`I(X:Y)` over `I(B:Y)`. Only the dimension of `X \\ B` enters.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

variable {δ : ℝ}

private theorem compare_information {φ η : EuclideanSpace ℂ (V → Fin q)}
    (hφ : ‖φ‖ = 1) (hη : ‖η‖ = 1) {X J S : Finset V} (hd : Disjoint X J)
    (hs : Disjoint S (X ∪ J)) {U : Matrix (V → Fin q) (V → Fin q) ℂ}
    (hu : U ∈ unitaryGroup _ ℂ) (hU : U ∈ supportedOperators (fun _ ↦ Fin q) S)
    (he : ‖toEuclideanLin U φ - η‖ ≤ δ) :
    regionMutualInformation φ X J - regionMutualInformation η X J ≤
      8 * √δ * Real.log (Real.exp 1 * (q : ℝ) ^ X.card) := by
  have hχ : ‖toEuclideanLin U φ‖ = 1 := (norm_toLp_mulVec_of_unitary hu φ.ofLp).trans hφ
  have hent (R : Finset V) (hR : R ⊆ X ∪ J) :
      regionEntropy (toEuclideanLin U φ) R = regionEntropy φ R :=
    vonNeumannEntropy_congr
      (regionState_toEuclideanLin_of_mem_supportedOperators (hs.mono_right hR) hU hu.1 φ) _ _
  have h := abs_regionMutualInformation_sub_le_of_traceDistance (fun _ ↦ Fin q) hχ hη hd
  have hd' := (traceDistance_vecMulVec_le_norm_sub hχ hη).trans he
  have hc : Fintype.card (RegionConfig (fun _ : V ↦ Fin q) X) = q ^ X.card := by
    change Fintype.card (X → Fin q) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hl := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one)
    (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr (Matrix.nonempty_of_trace_eq_one _
      (trace_regionState_eq_one hφ (D := X))))))
  rw [hc] at h hl
  push_cast at h hl
  simp only [regionMutualInformation, hent X Finset.subset_union_left,
    hent J Finset.subset_union_right, hent _ subset_rfl] at h ⊢
  exact (le_abs_self _).trans (h.trans (by gcongr))

theorem replica_increment {Ω : EuclideanSpace ℂ (V → Fin q)} (hΩ : ‖Ω‖ = 1)
    {A X B Y : Finset V} (hB : B ⊆ X) (hX : X ⊆ A) (hY : Disjoint Y A)
    {S : Finset (V ⊕ V)} (hs : Disjoint S ((X ∪ Y).disjSum ∅))
    {U : Matrix (V ⊕ V → Fin q) (V ⊕ V → Fin q) ℂ} (hu : U ∈ unitaryGroup _ ℂ)
    (hU : U ∈ supportedOperators (fun _ ↦ Fin q) S)
    (he : let Ψ := sumSitesProduct (X := fun _ : V ⊕ V ↦ Fin q) Ω Ω
          ‖toEuclideanLin U Ψ - toEuclideanLin (replicaSwapOp (Fin q) A) Ψ‖ ≤ δ) :
    regionMutualInformation Ω X Y - regionMutualInformation Ω B Y ≤
      8 * √δ * Real.log (Real.exp 1 * (q : ℝ) ^ (X \ B).card) := by
  let G := X \ B
  have hg : G ⊆ A := (Finset.sdiff_subset).trans hX
  have hd : Disjoint (G.disjSum (∅ : Finset V)) ((B ∪ Y).disjSum ∅) := by
    refine Finset.disjoint_left.mpr ?_
    rintro (x | x) hx hy
    · rw [Finset.inl_mem_disjSum] at hx hy
      exact (Finset.mem_union.mp hy).elim (Finset.mem_sdiff.mp hx).2
        (fun h ↦ Finset.disjoint_left.mp hY h (hg hx))
    · simp at hx
  have heq : G.disjSum (∅ : Finset V) ∪ (B ∪ Y).disjSum ∅ = (X ∪ Y).disjSum ∅ := by
    ext x
    rcases x with x | x <;> simp [G]
    grind
  have hψ : ‖sumSitesProduct (X := fun _ : V ⊕ V ↦ Fin q) Ω Ω‖ = 1 := by
    rw [norm_sumSitesProduct, hΩ, mul_one]
  have hF : replicaSwapOp (Fin q) A ∈ unitaryGroup _ ℂ := by
    rw [← sitePermOp_replicaSwap]; exact sitePermOp_mem_unitary _
  have hc := compare_information (η := toEuclideanLin (replicaSwapOp (Fin q) A)
    (sumSitesProduct (X := fun _ : V ⊕ V ↦ Fin q) Ω Ω)) hψ
    ((norm_toLp_mulVec_of_unitary hF _).trans hψ) hd (heq.symm ▸ hs) hu hU he
  rw [regionMutualInformation_sumSitesProduct_inl (X := fun _ : V ⊕ V ↦ Fin q) hΩ hΩ,
    swap_information hΩ hg (hB.trans hX) hY, Finset.card_disjSum, Finset.card_empty,
    add_zero] at hc
  rw [information_increment Ω hB Y]
  exact hc

end TNLean.PEPS.Approximation.Tips
