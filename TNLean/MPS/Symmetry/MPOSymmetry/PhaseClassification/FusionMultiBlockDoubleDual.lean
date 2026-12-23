/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockModularGroupLike

/-!
# Double-Dual Intertwiner `Φ_{a,b}^c` and Spectral Involution for Multi-Block Data

Constructs the triple-`F` double-dual intertwiner `Φ_{a,b}^c` on `Fin (Nf a b c)` for any
invertible solution `L` of `MultiBlockCoupledPentagon F` over a fusion ring (with no unitarity,
normalization, or pentagon assumption on `F`; Etingof–Nikshych–Ostrik 2005, Thm. 2.3):

* `cyclicFMat` and `doubleDualPhi`: the single cyclic `F`-matrix `T_{a,b,c}` and the triple
  product `Φ_{a,b}^c = T_{a,b,c} *ₘ T_{b,c*,a*} *ₘ T_{c*,a,b*}`.
* `MultiBlockWeakHopfData.pivotal_coprod_eq`: three-step cyclic coupled-pentagon identity
  `L^{a,b}_{w,x} (⊕_c G_{c,w,x} ⊗ Φ_{a,b}^c) K^{a,b}_{w,x} = ⊕_z (G_{a,z,x} ⊗ G_{b,w,z})`.
* `MultiBlockWeakHopfData.doubleDualPhi_sq`: comparing the square of `pivotal_coprod_eq` with
  `modularGroupLike_coprod` yields
  `(Φ_{a,b}^c)² = ((γ_a / γ_{a*})(γ_b / γ_{b*}) / (γ_c / γ_{c*})) • 1`.
* `trace_doubleDualPhi_cyclic`: cyclic invariance `Tr(Φ_{a,b}^c) = Tr(Φ_{b,c*}^{a*})`.
-/

open MPOTensor
open scoped BigOperators

noncomputable section

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

section DoubleDualDefs

variable {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {e : Fin r} {dual : Fin r → Fin r}

/-- Canonical equivalence `Fin (Nf a b c) ≃ Fin (Nf a** b** c**)` from `dual (dual x) = x`. -/
def tripleDualCast (hN : MPOTensor.IsFusionRing Nf e dual) (a b c : Fin r) :
    Fin (Nf a b c) ≃ Fin (Nf (dual (dual a)) (dual (dual b)) (dual (dual c))) :=
  finCongr (by rw [hN.dual_dual, hN.dual_dual, hN.dual_dual])

/-- Single cyclic `F`-matrix `T_{a,b,c}(η, μ) = F^{a, b, c*}_e((c, η, 0), (a*, μ, 0))`. -/
def cyclicFMat (hN : MPOTensor.IsFusionRing Nf e dual) (F : FusionFSymbols Nf) (a b c : Fin r) :
    Matrix (Fin (Nf a b c)) (Fin (Nf b (dual c) (dual a))) ℂ :=
  fun η μ ↦ F a b (dual c) e ⟨c, η, ⟨0, by rw [hN.apply_unit]; simp⟩⟩
    ⟨dual a, μ, ⟨0, by rw [hN.apply_unit]; simp⟩⟩

/-- Triple-`F` double-dual intertwiner `Φ_{a,b}^c = T_{a,b,c} *ₘ T_{b,c*,a*} *ₘ T_{c*,a**,b*}`
reindexed to a square matrix on `Fin (Nf a b c)`. -/
def doubleDualPhi (hN : MPOTensor.IsFusionRing Nf e dual) (F : FusionFSymbols Nf) (a b c : Fin r) :
    Matrix (Fin (Nf a b c)) (Fin (Nf a b c)) ℂ :=
  fun η₁ η₂ ↦
    (cyclicFMat hN F a b c *ₘ cyclicFMat hN F b (dual c) (dual a) *ₘ
      cyclicFMat hN F (dual c) (dual (dual a)) (dual b)) η₁ (tripleDualCast hN a b c η₂)

/-- Cyclic trace invariance `Tr(Φ_{a,b}^c) = Tr(Φ_{b,c*}^{a*})`. -/
theorem trace_doubleDualPhi_cyclic (hN : MPOTensor.IsFusionRing Nf e dual)
    (F : FusionFSymbols Nf) (a b c : Fin r) :
    (doubleDualPhi hN F a b c).trace = (doubleDualPhi hN F b (dual c) (dual a)).trace := by
  let T₁ := cyclicFMat hN F a b c
  let T₂ := cyclicFMat hN F b (dual c) (dual a)
  let T₃ : Matrix (Fin (Nf (dual c) (dual (dual a)) (dual b))) (Fin (Nf a b c)) ℂ :=
    fun ν η ↦ cyclicFMat hN F (dual c) (dual (dual a)) (dual b) ν (tripleDualCast hN a b c η)
  have h1 : doubleDualPhi hN F a b c = T₁ *ₘ T₂ *ₘ T₃ := by
    ext η₁ η₂
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
    dsimp only [doubleDualPhi, T₁, T₂, T₃]
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
  have h2 : doubleDualPhi hN F b (dual c) (dual a) = T₂ *ₘ (T₃ *ₘ T₁) := by
    ext μ₁ μ₂
    have hT₃T₁ : ∀ ν, (T₃ *ₘ T₁) ν μ₂ =
        (cyclicFMat hN F (dual c) (dual (dual a)) (dual b) *ₘ
          cyclicFMat hN F (dual (dual a)) (dual (dual b)) (dual (dual c))) ν
          (tripleDualCast hN b (dual c) (dual a) μ₂) := fun ν ↦ by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine (Finset.sum_congr rfl fun η _ ↦ congrArg _ ?_).trans
        (Equiv.sum_comp (tripleDualCast hN a b c)
          (fun η' ↦ cyclicFMat hN F (dual c) (dual (dual a)) (dual b) ν η' *
            cyclicFMat hN F (dual (dual a)) (dual (dual b)) (dual (dual c)) η'
              (tripleDualCast hN b (dual c) (dual a) μ₂)))
      have haux : ∀ (a' b' c' : Fin r) (ha : a' = a) (hb : b' = b) (hc : c' = c)
          (η' : Fin (Nf a' b' c')) (μ' : Fin (Nf b' (dual c') (dual a'))),
          cyclicFMat hN F a' b' c' η' μ' =
            cyclicFMat hN F a b c (finCongr (by rw [ha, hb, hc]) η')
              (finCongr (by rw [ha, hb, hc]) μ') := by
        intro a' b' c' ha hb hc; subst ha hb hc; intro _ _; rfl
      simpa [tripleDualCast] using
        (haux (dual (dual a)) (dual (dual b)) (dual (dual c))
          (hN.dual_dual a) (hN.dual_dual b) (hN.dual_dual c)
          (tripleDualCast hN a b c η) (tripleDualCast hN b (dual c) (dual a) μ₂)).symm
    dsimp only [doubleDualPhi]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [← hT₃T₁]; rw [Matrix.mul_apply]
  rw [h1, h2, Matrix.mul_assoc, Matrix.trace_mul_comm T₁ (T₂ *ₘ T₃), Matrix.mul_assoc]

end DoubleDualDefs

namespace MultiBlockWeakHopfData

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
variable {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
variable {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}

private theorem cyclic_L_step (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b c : Fin r) (w x z : Fin s)
    (j : Fin (M b w z)) (k : Fin (M (dual c) x w))
    (l : Fin (M (dual a) x z)) (μ : Fin (Nf b (dual c) (dual a))) :
    L b (dual c) x z ⟨w, j, k⟩ ⟨dual a, l, μ⟩ =
      ∑ i : Fin (M a z x), ∑ n : Fin (M c w x), ∑ η : Fin (Nf a b c),
        hd.Ci a x z l i * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ *
          multiBlockPairC hd.hN hd.hMe L c x w n k * cyclicFMat hd.hN F a b c η μ := by
  have hPent : ∀ i : Fin (M a z x),
      (∑ n : Fin (M c w x), ∑ η : Fin (Nf a b c),
        L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ * multiBlockPairC hd.hN hd.hMe L c x w n k *
          cyclicFMat hd.hN F a b c η μ) =
      ∑ l' : Fin (M (dual a) x z),
        L b (dual c) x z ⟨w, j, k⟩ ⟨dual a, l', μ⟩ * multiBlockPairC hd.hN hd.hMe L a x z i l' := by
    intro i
    have hP := hd.hPent a b (dual c) e (dual a) x x z w i j k
      ⟨0, by rw [hd.hMe]; simp⟩ μ ⟨0, by rw [hd.hN.apply_unit]; simp⟩
    rw [Finset.sum_eq_single c (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun χ' _ ↦ by
        have h0 : Nf v (dual c) e = 0 := by
          rw [hd.hN.apply_unit]; simp only [ite_eq_right_iff]
          intro h; exact (hv (by
            have := congrArg dual h; simpa [hd.hN.dual_dual] using this.symm)).elim
        exact absurd χ'.isLt (by omega)) (by simp)] at hP
    have hN1 : Nf c (dual c) e = 1 := by rw [hd.hN.apply_unit]; simp
    have hcol : ∀ (n : Fin (M c w x)) (η : Fin (Nf a b c)),
        (∑ χ' : Fin (Nf c (dual c) e),
          L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ *
            L c (dual c) x x ⟨w, n, k⟩ ⟨e, ⟨0, by rw [hd.hMe]; simp⟩, χ'⟩ *
            F a b (dual c) e ⟨c, η, χ'⟩ ⟨dual a, μ, ⟨0, by rw [hd.hN.apply_unit]; simp⟩⟩) =
        L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ * multiBlockPairC hd.hN hd.hMe L c x w n k *
          cyclicFMat hd.hN F a b c η μ := fun n η ↦ by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (Nf c (dual c) e))
        (fun χ' _ hχ ↦ absurd (Fin.ext (by have := χ'.isLt; omega)) hχ) (by simp)]
      rfl
    simp_rw [hcol] at hP
    exact hP
  calc L b (dual c) x z ⟨w, j, k⟩ ⟨dual a, l, μ⟩
      = ∑ l' : Fin (M (dual a) x z),
          L b (dual c) x z ⟨w, j, k⟩ ⟨dual a, l', μ⟩ * (if l = l' then 1 else 0) := by
        rw [Finset.sum_eq_single l (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]; simp
    _ = ∑ l' : Fin (M (dual a) x z), L b (dual c) x z ⟨w, j, k⟩ ⟨dual a, l', μ⟩ *
          (∑ i : Fin (M a z x), hd.Ci a x z l i * multiBlockPairC hd.hN hd.hMe L a x z i l') := by
        refine Finset.sum_congr rfl fun l' _ ↦ congrArg _ ?_
        have h := congrFun (congrFun (hd.hCiC a x z) l) l'
        rw [Matrix.mul_apply, Matrix.one_apply] at h; exact h.symm
    _ = ∑ i : Fin (M a z x), hd.Ci a x z l i *
          (∑ l' : Fin (M (dual a) x z),
            L b (dual c) x z ⟨w, j, k⟩ ⟨dual a, l', μ⟩ *
              multiBlockPairC hd.hN hd.hMe L a x z i l') := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : Fin (M a z x), ∑ n : Fin (M c w x), ∑ η : Fin (Nf a b c),
          hd.Ci a x z l i * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ *
            multiBlockPairC hd.hN hd.hMe L c x w n k * cyclicFMat hd.hN F a b c η μ := by
        simp_rw [← hPent, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem L_dual_dual (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b c : Fin r) (w x z : Fin s)
    (i : Fin (M a z x)) (j : Fin (M b w z)) (n : Fin (M c w x)) (η : Fin (Nf a b c)) :
    L (dual (dual a)) (dual (dual b)) w x
      ⟨z, multiBlockDualCast hd.hN a z x i, multiBlockDualCast hd.hN b w z j⟩
      ⟨dual (dual c), multiBlockDualCast hd.hN c w x n, tripleDualCast hd.hN a b c η⟩ =
      L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ := by
  have haux : ∀ (a' b' c' : Fin r) (ha : a' = a) (hb : b' = b) (hc : c' = c)
      (i' : Fin (M a' z x)) (j' : Fin (M b' w z)) (n' : Fin (M c' w x)) (η' : Fin (Nf a' b' c')),
      L a' b' w x ⟨z, i', j'⟩ ⟨c', n', η'⟩ =
        L a b w x ⟨z, finCongr (by rw [ha]) i', finCongr (by rw [hb]) j'⟩
          ⟨c, finCongr (by rw [hc]) n', finCongr (by rw [ha, hb, hc]) η'⟩ := by
    intro a' b' c' ha hb hc; subst ha hb hc; intro _ _ _ _; rfl
  simpa [multiBlockDualCast, tripleDualCast] using
    haux (dual (dual a)) (dual (dual b)) (dual (dual c))
      (hd.hN.dual_dual a) (hd.hN.dual_dual b) (hd.hN.dual_dual c)
      (multiBlockDualCast hd.hN a z x i) (multiBlockDualCast hd.hN b w z j)
      (multiBlockDualCast hd.hN c w x n) (tripleDualCast hd.hN a b c η)

private theorem pivotal_L_intertwine (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b c : Fin r) (w x z : Fin s)
    (i₀ : Fin (M a z x)) (j₀ : Fin (M b w z)) (n₀ : Fin (M c w x)) (η₀ : Fin (Nf a b c)) :
    L a b w x ⟨z, i₀, j₀⟩ ⟨c, n₀, η₀⟩ =
      ∑ i : Fin (M a z x), ∑ j : Fin (M b w z), ∑ n : Fin (M c w x), ∑ η : Fin (Nf a b c),
        hd.pivotalMatInv a z x i₀ i * hd.pivotalMatInv b w z j₀ j *
          L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ * hd.pivotalMat c w x n n₀ *
          doubleDualPhi hd.hN F a b c η η₀ := by
  have hstep2 : ∀ (k : Fin (M (dual c) x w)) (m : Fin (M (dual b) z w))
      (ν : Fin (Nf (dual c) (dual (dual a)) (dual b))),
      L (dual c) (dual (dual a)) z w ⟨x, k, multiBlockDualCast hd.hN a z x i₀⟩ ⟨dual b, m, ν⟩ =
        hd.lam x * (hd.lam z)⁻¹ *
          ∑ i : Fin (M a z x), ∑ j : Fin (M b w z), ∑ n : Fin (M c w x),
            ∑ η : Fin (Nf a b c), ∑ μ : Fin (Nf b (dual c) (dual a)),
              hd.pivotalMatInv a z x i₀ i * hd.Ci b z w m j *
                L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ * multiBlockPairC hd.hN hd.hMe L c x w n k *
                (cyclicFMat hd.hN F a b c η μ *
                  cyclicFMat hd.hN F b (dual c) (dual a) μ ν) := by
    intro k m ν
    rw [hd.cyclic_L_step b (dual c) (dual a) x z w k (multiBlockDualCast hd.hN a z x i₀) m ν]
    simp_rw [hd.cyclic_L_step a b c w x z]
    have hGinv : ∀ i : Fin (M a z x), (∑ l : Fin (M (dual a) x z),
        hd.Ci a x z l i *
          multiBlockPairC hd.hN hd.hMe L (dual a) z x l (multiBlockDualCast hd.hN a z x i₀)) =
        hd.lam x * (hd.lam z)⁻¹ * hd.pivotalMatInv a z x i₀ i := fun i ↦ by
      dsimp only [pivotalMatInv]
      rw [Matrix.smul_apply, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, smul_eq_mul, pairCDual]
      have hlam : hd.lam x * (hd.lam z)⁻¹ * (hd.lam z * (hd.lam x)⁻¹) = 1 := by
        field_simp [hd.hlam x, hd.hlam z]
      rw [← mul_assoc, hlam, one_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hexp : ∀ (j : Fin (M b w z)) (l : Fin (M (dual a) x z))
        (μ : Fin (Nf b (dual c) (dual a))),
        hd.Ci b z w m j * (∑ i, ∑ n, ∑ η, hd.Ci a x z l i * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ *
          multiBlockPairC hd.hN hd.hMe L c x w n k * cyclicFMat hd.hN F a b c η μ) *
        multiBlockPairC hd.hN hd.hMe L (dual a) z x l (multiBlockDualCast hd.hN a z x i₀) *
        cyclicFMat hd.hN F b (dual c) (dual a) μ ν =
        ∑ i, ∑ n, ∑ η, (hd.Ci a x z l i *
          multiBlockPairC hd.hN hd.hMe L (dual a) z x l (multiBlockDualCast hd.hN a z x i₀)) *
          (hd.Ci b z w m j * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ *
            multiBlockPairC hd.hN hd.hMe L c x w n k *
            (cyclicFMat hd.hN F a b c η μ * cyclicFMat hd.hN F b (dual c) (dual a) μ ν)) :=
      fun j l μ ↦ by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpull_l : ∀ (j : Fin (M b w z)),
        (∑ l : Fin (M (dual a) x z), ∑ μ : Fin (Nf b (dual c) (dual a)),
          ∑ i : Fin (M a z x), ∑ n : Fin (M c w x), ∑ η : Fin (Nf a b c),
            (hd.Ci a x z l i *
              multiBlockPairC hd.hN hd.hMe L (dual a) z x l (multiBlockDualCast hd.hN a z x i₀)) *
            (hd.Ci b z w m j * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ *
              multiBlockPairC hd.hN hd.hMe L c x w n k *
              (cyclicFMat hd.hN F a b c η μ * cyclicFMat hd.hN F b (dual c) (dual a) μ ν))) =
        ∑ i, ∑ n, ∑ η, ∑ μ, (∑ l, hd.Ci a x z l i *
            multiBlockPairC hd.hN hd.hMe L (dual a) z x l (multiBlockDualCast hd.hN a z x i₀)) *
          (hd.Ci b z w m j * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ *
            multiBlockPairC hd.hN hd.hMe L c x w n k *
            (cyclicFMat hd.hN F a b c η μ * cyclicFMat hd.hN F b (dual c) (dual a) μ ν)) :=
      fun j ↦ by
        have h1 : ∀ l, (∑ μ, ∑ i, ∑ n, ∑ η,
            (hd.Ci a x z l i *
              multiBlockPairC hd.hN hd.hMe L (dual a) z x l (multiBlockDualCast hd.hN a z x i₀)) *
            (hd.Ci b z w m j * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ *
              multiBlockPairC hd.hN hd.hMe L c x w n k *
              (cyclicFMat hd.hN F a b c η μ * cyclicFMat hd.hN F b (dual c) (dual a) μ ν))) =
            ∑ i, ∑ n, ∑ η, ∑ μ,
            (hd.Ci a x z l i *
              multiBlockPairC hd.hN hd.hMe L (dual a) z x l (multiBlockDualCast hd.hN a z x i₀)) *
            (hd.Ci b z w m j * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ *
              multiBlockPairC hd.hN hd.hMe L c x w n k *
              (cyclicFMat hd.hN F a b c η μ * cyclicFMat hd.hN F b (dual c) (dual a) μ ν)) :=
          fun _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
        simp_rw [h1]
        refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))).trans ?_
        simp_rw [← Finset.sum_mul]
    refine (Finset.sum_congr rfl fun j _ ↦ (Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun μ _ ↦ hexp j l μ).trans (hpull_l j)).trans ?_
    simp_rw [hGinv]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [← hd.L_dual_dual a b c w x z i₀ j₀ n₀ η₀,
    hd.cyclic_L_step (dual c) (dual (dual a)) (dual b) z w x
      (multiBlockDualCast hd.hN a z x i₀) (multiBlockDualCast hd.hN b w z j₀)
      (multiBlockDualCast hd.hN c w x n₀) (tripleDualCast hd.hN a b c η₀)]
  simp_rw [hstep2]
  have hGc : ∀ n : Fin (M c w x), (∑ k : Fin (M (dual c) x w),
      hd.Ci (dual c) w x (multiBlockDualCast hd.hN c w x n₀) k *
        multiBlockPairC hd.hN hd.hMe L c x w n k) =
      hd.lam w * (hd.lam x)⁻¹ * hd.pivotalMat c w x n n₀ := fun n ↦ by
    dsimp only [pivotalMat]; rw [Matrix.smul_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, smul_eq_mul, pairCDualInv]
    have hlam : hd.lam w * (hd.lam x)⁻¹ * (hd.lam x * (hd.lam w)⁻¹) = 1 := by
      field_simp [hd.hlam w, hd.hlam x]
    rw [← mul_assoc, hlam, one_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hGb : ∀ j : Fin (M b w z), (∑ m : Fin (M (dual b) z w),
      hd.Ci b z w m j *
        multiBlockPairC hd.hN hd.hMe L (dual b) w z m (multiBlockDualCast hd.hN b w z j₀)) =
      hd.lam z * (hd.lam w)⁻¹ * hd.pivotalMatInv b w z j₀ j := fun j ↦ by
    dsimp only [pivotalMatInv]
    rw [Matrix.smul_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, smul_eq_mul, pairCDual]
    have hlam : hd.lam z * (hd.lam w)⁻¹ * (hd.lam w * (hd.lam z)⁻¹) = 1 := by
      field_simp [hd.hlam z, hd.hlam w]
    rw [← mul_assoc, hlam, one_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlam3 : hd.lam x * (hd.lam z)⁻¹ * (hd.lam w * (hd.lam x)⁻¹) *
      (hd.lam z * (hd.lam w)⁻¹) = 1 := by
    field_simp [hd.hlam x, hd.hlam z, hd.hlam w]
  have hre : ∀ (k : Fin (M (dual c) x w)) (m : Fin (M (dual b) z w))
      (ν : Fin (Nf (dual c) (dual (dual a)) (dual b))),
      hd.Ci (dual c) w x (multiBlockDualCast hd.hN c w x n₀) k *
        (hd.lam x * (hd.lam z)⁻¹ * ∑ i, ∑ j, ∑ n, ∑ η, ∑ μ,
          hd.pivotalMatInv a z x i₀ i * hd.Ci b z w m j * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ *
            multiBlockPairC hd.hN hd.hMe L c x w n k *
            (cyclicFMat hd.hN F a b c η μ * cyclicFMat hd.hN F b (dual c) (dual a) μ ν)) *
        multiBlockPairC hd.hN hd.hMe L (dual b) w z m (multiBlockDualCast hd.hN b w z j₀) *
        cyclicFMat hd.hN F (dual c) (dual (dual a)) (dual b) ν (tripleDualCast hd.hN a b c η₀) =
      ∑ i, ∑ j, ∑ n, ∑ η, ∑ μ,
        (hd.lam x * (hd.lam z)⁻¹ * hd.pivotalMatInv a z x i₀ i * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩) *
        (hd.Ci (dual c) w x (multiBlockDualCast hd.hN c w x n₀) k *
          multiBlockPairC hd.hN hd.hMe L c x w n k) *
        (hd.Ci b z w m j *
          multiBlockPairC hd.hN hd.hMe L (dual b) w z m (multiBlockDualCast hd.hN b w z j₀)) *
        (cyclicFMat hd.hN F a b c η μ * cyclicFMat hd.hN F b (dual c) (dual a) μ ν *
          cyclicFMat hd.hN F (dual c) (dual (dual a)) (dual b) ν
            (tripleDualCast hd.hN a b c η₀)) := fun k m ν ↦ by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpull1 : ∀ {α β γ δ ε ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
      [Fintype ε] [Fintype ι] (g : ι → α → β → γ → δ → ε → ℂ),
      (∑ t, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, g t a b c d e) =
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ t, g t a b c d e := fun _ ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))))
  have hpull_ν : ∀ k m, (∑ ν, ∑ i, ∑ j, ∑ n, ∑ η, ∑ μ,
      (hd.lam x * (hd.lam z)⁻¹ * hd.pivotalMatInv a z x i₀ i * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩) *
      (hd.Ci (dual c) w x (multiBlockDualCast hd.hN c w x n₀) k *
        multiBlockPairC hd.hN hd.hMe L c x w n k) *
      (hd.Ci b z w m j *
        multiBlockPairC hd.hN hd.hMe L (dual b) w z m (multiBlockDualCast hd.hN b w z j₀)) *
      (cyclicFMat hd.hN F a b c η μ * cyclicFMat hd.hN F b (dual c) (dual a) μ ν *
        cyclicFMat hd.hN F (dual c) (dual (dual a)) (dual b) ν
          (tripleDualCast hd.hN a b c η₀))) =
      ∑ i, ∑ j, ∑ n, ∑ η,
        (hd.lam x * (hd.lam z)⁻¹ * hd.pivotalMatInv a z x i₀ i * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩) *
        (hd.Ci (dual c) w x (multiBlockDualCast hd.hN c w x n₀) k *
          multiBlockPairC hd.hN hd.hMe L c x w n k) *
        (hd.Ci b z w m j *
          multiBlockPairC hd.hN hd.hMe L (dual b) w z m (multiBlockDualCast hd.hN b w z j₀)) *
        doubleDualPhi hd.hN F a b c η η₀ := fun k m ↦ by
    rw [hpull1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
    simp only [← Finset.mul_sum]; congr 1
    dsimp only [doubleDualPhi]
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
  have hpull_m : ∀ k, (∑ m, ∑ i, ∑ j, ∑ n, ∑ η,
      (hd.lam x * (hd.lam z)⁻¹ * hd.pivotalMatInv a z x i₀ i * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩) *
      (hd.Ci (dual c) w x (multiBlockDualCast hd.hN c w x n₀) k *
        multiBlockPairC hd.hN hd.hMe L c x w n k) *
      (hd.Ci b z w m j *
        multiBlockPairC hd.hN hd.hMe L (dual b) w z m (multiBlockDualCast hd.hN b w z j₀)) *
      doubleDualPhi hd.hN F a b c η η₀) =
      ∑ i, ∑ j, ∑ n, ∑ η,
        (hd.lam x * (hd.lam z)⁻¹ * hd.pivotalMatInv a z x i₀ i * L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩) *
        (hd.Ci (dual c) w x (multiBlockDualCast hd.hN c w x n₀) k *
          multiBlockPairC hd.hN hd.hMe L c x w n k) *
        (hd.lam z * (hd.lam w)⁻¹ * hd.pivotalMatInv b w z j₀ j) *
        doubleDualPhi hd.hN F a b c η η₀ := fun k ↦ by
    refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))).trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hGb j]
  refine (Finset.sum_congr rfl fun k _ ↦ (Finset.sum_congr rfl fun m _ ↦
    (Finset.sum_congr rfl fun ν _ ↦ hre k m ν).trans (hpull_ν k m)).trans (hpull_m k)).trans ?_
  refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hGc n]
  linear_combination hd.pivotalMatInv a z x i₀ i * hd.pivotalMatInv b w z j₀ j *
    L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ * hd.pivotalMat c w x n n₀ *
    doubleDualPhi hd.hN F a b c η η₀ * hlam3

/-- Block-diagonal pivotal matrix `⊕_z (G_{a,z,x} ⊗ G_{b,w,z})` on sequential multiplicities. -/
def seqPivotalMat (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a b : Fin r) (w x : Fin s) :
    Matrix (SequentialActionMultiplicity M a b w x) (SequentialActionMultiplicity M a b w x) ℂ :=
  fun ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩ ↦
    if hz : z₁ = z₂ then
      hd.pivotalMat a z₁ x i₁ (hz ▸ i₂) * hd.pivotalMat b w z₁ j₁ (hz ▸ j₂) else 0

/-- Block-diagonal fusion matrix `⊕_c (G_{c,w,x} ⊗ Φ_{a,b}^c)` on fusion target multiplicities. -/
def fusPivotalPhiMat (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a b : Fin r) (w x : Fin s) :
    Matrix (FusionActionMultiplicity Nf M a b w x) (FusionActionMultiplicity Nf M a b w x) ℂ :=
  fun ⟨c₁, n₁, η₁⟩ ⟨c₂, n₂, η₂⟩ ↦
    if hc : c₁ = c₂ then
      hd.pivotalMat c₁ w x n₁ (hc ▸ n₂) * doubleDualPhi hd.hN F a b c₁ η₁ (hc ▸ η₂) else 0

/-- **Pivotal coproduct intertwiner identity:**
`L^{a,b}_{w,x} *ₘ (⊕_c G_{c,w,x} ⊗ Φ_{a,b}^c) *ₘ K^{a,b}_{w,x} = ⊕_z (G_{a,z,x} ⊗ G_{b,w,z})`. -/
theorem pivotal_coprod_eq (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (w x : Fin s) :
    L a b w x *ₘ hd.fusPivotalPhiMat a b w x *ₘ K a b w x = hd.seqPivotalMat a b w x := by
  have h1 : hd.seqPivotalMat a b w x *ₘ L a b w x = L a b w x *ₘ hd.fusPivotalPhiMat a b w x := by
    ext ⟨z, i₁, j₁⟩ ⟨c, n₀, η₀⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, seqPivotalMat, fusPivotalPhiMat]
    rw [Finset.sum_eq_single z (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp),
      Finset.sum_eq_single c (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)]
    simp only [↓reduceDIte]
    have hL := fun i₀ j₀ ↦ hd.pivotal_L_intertwine a b c w x z i₀ j₀ n₀ η₀
    simp_rw [hL]
    have hGiG : ∀ i : Fin (M a z x), (∑ i₀ : Fin (M a z x),
        hd.pivotalMat a z x i₁ i₀ * hd.pivotalMatInv a z x i₀ i) = if i₁ = i then 1 else 0 :=
      fun i ↦ by
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrFun (congrFun (hd.pivotalMat_mul_inv a z x) i₁) i
    have hGbGb : ∀ j : Fin (M b w z), (∑ j₀ : Fin (M b w z),
        hd.pivotalMat b w z j₁ j₀ * hd.pivotalMatInv b w z j₀ j) = if j₁ = j then 1 else 0 :=
      fun j ↦ by
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrFun (congrFun (hd.pivotalMat_mul_inv b w z) j₁) j
    have hre : (∑ i₀ : Fin (M a z x), ∑ j₀ : Fin (M b w z),
        hd.pivotalMat a z x i₁ i₀ * hd.pivotalMat b w z j₁ j₀ *
          ∑ i, ∑ j, ∑ n, ∑ η, hd.pivotalMatInv a z x i₀ i * hd.pivotalMatInv b w z j₀ j *
            L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ * hd.pivotalMat c w x n n₀ *
            doubleDualPhi hd.hN F a b c η η₀) =
        ∑ i, ∑ j, ∑ n, ∑ η,
          (∑ i₀, hd.pivotalMat a z x i₁ i₀ * hd.pivotalMatInv a z x i₀ i) *
          (∑ j₀, hd.pivotalMat b w z j₁ j₀ * hd.pivotalMatInv b w z j₀ j) *
          (L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ * hd.pivotalMat c w x n n₀ *
            doubleDualPhi hd.hN F a b c η η₀) := by
      have ha : ∀ i₀ j₀, hd.pivotalMat a z x i₁ i₀ * hd.pivotalMat b w z j₁ j₀ *
          (∑ i, ∑ j, ∑ n, ∑ η, hd.pivotalMatInv a z x i₀ i * hd.pivotalMatInv b w z j₀ j *
            L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ * hd.pivotalMat c w x n n₀ *
            doubleDualPhi hd.hN F a b c η η₀) =
          ∑ i, ∑ j, ∑ n, ∑ η,
            (hd.pivotalMat a z x i₁ i₀ * hd.pivotalMatInv a z x i₀ i) *
            (hd.pivotalMat b w z j₁ j₀ * hd.pivotalMatInv b w z j₀ j) *
            (L a b w x ⟨z, i, j⟩ ⟨c, n, η⟩ * hd.pivotalMat c w x n n₀ *
              doubleDualPhi hd.hN F a b c η η₀) := fun i₀ j₀ ↦ by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [ha]
      have hpull4 : ∀ {ι α β γ δ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
          [Fintype δ] (g : ι → α → β → γ → δ → ℂ),
          (∑ t, ∑ a, ∑ b, ∑ c, ∑ d, g t a b c d) =
            ∑ a, ∑ b, ∑ c, ∑ d, ∑ t, g t a b c d := fun _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))
      refine (Finset.sum_congr rfl fun _ _ ↦ hpull4 _).trans ?_
      rw [hpull4]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hre]; simp_rw [hGiG, hGbGb]
    rw [Finset.sum_eq_single i₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp),
      Finset.sum_eq_single j₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
    simp only [↓reduceIte, one_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← h1, Matrix.mul_assoc, hd.hLK, Matrix.mul_one]

/-- **Spectral involution identity:**
`(Φ_{a,b}^c)² = ((γ_a / γ_{a*})(γ_b / γ_{b*}) / (γ_c / γ_{c*})) • 1`. -/
theorem doubleDualPhi_sq (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b c : Fin r) :
    doubleDualPhi hd.hN F a b c *ₘ doubleDualPhi hd.hN F a b c =
      ((hd.γ a * (hd.γ (dual a))⁻¹) * (hd.γ b * (hd.γ (dual b))⁻¹) *
        (hd.γ c * (hd.γ (dual c))⁻¹)⁻¹) • 1 := by
  obtain ⟨w, hwpos⟩ := exists_multiBlockMult_pos_of_isFusionRing hd.hN hd.hMe
    (fun a b x y ↦ ⟨K a b x y, hd.hLK a b x y, hd.hKL a b x y⟩) c hd.t₀
  let Gc := hd.pivotalMat c w hd.t₀
  have hGc2_ne : ∃ n₁ n₂ : Fin (M c w hd.t₀), (Gc *ₘ Gc) n₁ n₂ ≠ 0 := by
    let n0 : Fin (M c w hd.t₀) := ⟨0, hwpos⟩
    by_contra hall; push Not at hall
    have hmul : (Gc *ₘ Gc) *ₘ (hd.pivotalMatInv c w hd.t₀ *ₘ hd.pivotalMatInv c w hd.t₀) = 1 := by
      calc (Gc *ₘ Gc) *ₘ (hd.pivotalMatInv c w hd.t₀ *ₘ hd.pivotalMatInv c w hd.t₀)
          = Gc *ₘ ((Gc *ₘ hd.pivotalMatInv c w hd.t₀) *ₘ hd.pivotalMatInv c w hd.t₀) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hd.pivotalMat_mul_inv, Matrix.one_mul, hd.pivotalMat_mul_inv]
    have h0 : ((Gc *ₘ Gc) *ₘ (hd.pivotalMatInv c w hd.t₀ *ₘ hd.pivotalMatInv c w hd.t₀)) n0 n0 =
        0 := by rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by simp [hall n0 k]
    rw [hmul, Matrix.one_apply_eq] at h0; exact one_ne_zero h0
  rcases hGc2_ne with ⟨n₁, n₂, hne⟩
  have hsq : hd.fusPivotalPhiMat a b w hd.t₀ *ₘ hd.fusPivotalPhiMat a b w hd.t₀ =
      K a b w hd.t₀ *ₘ (hd.seqPivotalMat a b w hd.t₀ *ₘ hd.seqPivotalMat a b w hd.t₀) *ₘ
        L a b w hd.t₀ := by
    have h1 := hd.pivotal_coprod_eq a b w hd.t₀
    have h2 : L a b w hd.t₀ *ₘ
          (hd.fusPivotalPhiMat a b w hd.t₀ *ₘ hd.fusPivotalPhiMat a b w hd.t₀) *ₘ
        K a b w hd.t₀ = hd.seqPivotalMat a b w hd.t₀ *ₘ hd.seqPivotalMat a b w hd.t₀ := by
      calc L a b w hd.t₀ *ₘ
              (hd.fusPivotalPhiMat a b w hd.t₀ *ₘ hd.fusPivotalPhiMat a b w hd.t₀) *ₘ
              K a b w hd.t₀
          = (L a b w hd.t₀ *ₘ hd.fusPivotalPhiMat a b w hd.t₀) *ₘ
              ((K a b w hd.t₀ *ₘ L a b w hd.t₀) *ₘ hd.fusPivotalPhiMat a b w hd.t₀) *ₘ
              K a b w hd.t₀ := by rw [hd.hKL, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = (L a b w hd.t₀ *ₘ hd.fusPivotalPhiMat a b w hd.t₀ *ₘ K a b w hd.t₀) *ₘ
              (L a b w hd.t₀ *ₘ hd.fusPivotalPhiMat a b w hd.t₀ *ₘ K a b w hd.t₀) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1]
    rw [← h2]
    calc hd.fusPivotalPhiMat a b w hd.t₀ *ₘ hd.fusPivotalPhiMat a b w hd.t₀
        = (K a b w hd.t₀ *ₘ L a b w hd.t₀) *ₘ
            (hd.fusPivotalPhiMat a b w hd.t₀ *ₘ hd.fusPivotalPhiMat a b w hd.t₀) *ₘ
            (K a b w hd.t₀ *ₘ L a b w hd.t₀) := by rw [hd.hKL, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hMod : K a b w hd.t₀ *ₘ (hd.seqPivotalMat a b w hd.t₀ *ₘ hd.seqPivotalMat a b w hd.t₀) *ₘ
        L a b w hd.t₀ =
      fun ⟨c₁, m₁, η₁⟩ ⟨c₂, m₂, η₂⟩ ↦
        if hc : c₁ = c₂ then
          if η₁ = hc ▸ η₂ then
            ((hd.γ a * (hd.γ (dual a))⁻¹) * (hd.γ b * (hd.γ (dual b))⁻¹) *
              (hd.γ c₁ * (hd.γ (dual c₁))⁻¹)⁻¹) *
              (hd.pivotalMat c₁ w hd.t₀ *ₘ hd.pivotalMat c₁ w hd.t₀) m₁ (hc ▸ m₂)
          else 0 else 0 := by
    let D : Matrix (FusionActionMultiplicity Nf M a b w hd.t₀)
        (FusionActionMultiplicity Nf M a b w hd.t₀) ℂ :=
      fun ⟨c₁, m₁, η₁⟩ ⟨c₂, m₂, η₂⟩ ↦
        if hc : c₁ = c₂ then if η₁ = hc ▸ η₂ then
          hd.γ (dual c₁) * (hd.γ c₁)⁻¹ *
            (hd.pivotalMat c₁ w hd.t₀ *ₘ hd.pivotalMat c₁ w hd.t₀) m₁ (hc ▸ m₂) else 0 else 0
    have hLMod : L a b w hd.t₀ *ₘ D *ₘ K a b w hd.t₀ =
        (hd.γ (dual a) * (hd.γ a)⁻¹ * (hd.γ (dual b) * (hd.γ b)⁻¹)) •
          (hd.seqPivotalMat a b w hd.t₀ *ₘ hd.seqPivotalMat a b w hd.t₀) := by
      ext ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
      have hLHS_s : (∑ p : FusionActionMultiplicity Nf M a b w hd.t₀,
          (∑ q : FusionActionMultiplicity Nf M a b w hd.t₀,
            L a b w hd.t₀ ⟨z₁, i₁, j₁⟩ q * D q p) * K a b w hd.t₀ p ⟨z₂, i₂, j₂⟩) =
          ∑ d : Fin r, ∑ μ : Fin (Nf a b d), ∑ l₁ : Fin (M d w hd.t₀), ∑ l₂ : Fin (M d w hd.t₀),
            L a b w hd.t₀ ⟨z₁, i₁, j₁⟩ ⟨d, l₁, μ⟩ *
              (hd.γ (dual d) * (hd.γ d)⁻¹ *
                (hd.pivotalMat d w hd.t₀ *ₘ hd.pivotalMat d w hd.t₀) l₁ l₂) *
              K a b w hd.t₀ ⟨d, l₂, μ⟩ ⟨z₂, i₂, j₂⟩ := by
        simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        have hcol : ∀ l₂ : Fin (M d w hd.t₀), (∑ d', ∑ l₁', ∑ μ',
            L a b w hd.t₀ ⟨z₁, i₁, j₁⟩ ⟨d', l₁', μ'⟩ * D ⟨d', l₁', μ'⟩ ⟨d, l₂, μ⟩) =
            ∑ l₁ : Fin (M d w hd.t₀), L a b w hd.t₀ ⟨z₁, i₁, j₁⟩ ⟨d, l₁, μ⟩ *
              (hd.γ (dual d) * (hd.γ d)⁻¹ *
                (hd.pivotalMat d w hd.t₀ *ₘ hd.pivotalMat d w hd.t₀) l₁ l₂) := fun l₂ ↦ by
          rw [Finset.sum_eq_single d (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [D, h]) (by simp)]
          refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
          rw [Finset.sum_eq_single μ (fun _ _ h ↦ by simp [D, h]) (by simp)]
          simp [D]
        simp_rw [hcol, Finset.sum_mul]; exact Finset.sum_comm
      rw [hLHS_s, hd.modularGroupLike_coprod a b w hd.t₀ z₁ z₂ i₁ j₁ i₂ j₂]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [Matrix.mul_apply]; simp only [Fintype.sum_sigma, Fintype.sum_prod_type, seqPivotalMat]
      rw [Finset.sum_eq_single z₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
      by_cases hz : z₁ = z₂
      · subst hz; simp only [↓reduceDIte]
        have hprod : (∑ i' : Fin (M a z₁ hd.t₀), ∑ j' : Fin (M b w z₁),
            hd.pivotalMat a z₁ hd.t₀ i₁ i' * hd.pivotalMat b w z₁ j₁ j' *
              (hd.pivotalMat a z₁ hd.t₀ i' i₂ * hd.pivotalMat b w z₁ j' j₂)) =
            (hd.pivotalMat a z₁ hd.t₀ *ₘ hd.pivotalMat a z₁ hd.t₀) i₁ i₂ *
              (hd.pivotalMat b w z₁ *ₘ hd.pivotalMat b w z₁) j₁ j₂ := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring)
        rw [hprod]; ring
      · simp [hz]
    have hD : D = (hd.γ (dual a) * (hd.γ a)⁻¹ * (hd.γ (dual b) * (hd.γ b)⁻¹)) •
        (K a b w hd.t₀ *ₘ (hd.seqPivotalMat a b w hd.t₀ *ₘ hd.seqPivotalMat a b w hd.t₀) *ₘ
          L a b w hd.t₀) := by
      calc D = K a b w hd.t₀ *ₘ (L a b w hd.t₀ *ₘ D *ₘ K a b w hd.t₀) *ₘ L a b w hd.t₀ := by
            calc D = (K a b w hd.t₀ *ₘ L a b w hd.t₀) *ₘ D *ₘ (K a b w hd.t₀ *ₘ L a b w hd.t₀) := by
                  rw [hd.hKL, Matrix.one_mul, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hLMod, Matrix.mul_smul, Matrix.smul_mul]
    ext ⟨c₁, m₁, η₁⟩ ⟨c₂, m₂, η₂⟩
    have hD_ent := congrFun (congrFun hD ⟨c₁, m₁, η₁⟩) ⟨c₂, m₂, η₂⟩
    simp only [Matrix.smul_apply, smul_eq_mul, D] at hD_ent
    have hsc : hd.γ (dual a) * (hd.γ a)⁻¹ * (hd.γ (dual b) * (hd.γ b)⁻¹) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (hd.hγ _) (inv_ne_zero (hd.hγ _)))
        (mul_ne_zero (hd.hγ _) (inv_ne_zero (hd.hγ _)))
    have hsolve : (K a b w hd.t₀ *ₘ
        (hd.seqPivotalMat a b w hd.t₀ *ₘ hd.seqPivotalMat a b w hd.t₀) *ₘ
        L a b w hd.t₀) ⟨c₁, m₁, η₁⟩ ⟨c₂, m₂, η₂⟩ =
        (hd.γ (dual a) * (hd.γ a)⁻¹ * (hd.γ (dual b) * (hd.γ b)⁻¹))⁻¹ *
          (if hc : c₁ = c₂ then if η₁ = hc ▸ η₂ then hd.γ (dual c₁) * (hd.γ c₁)⁻¹ *
            (hd.pivotalMat c₁ w hd.t₀ *ₘ hd.pivotalMat c₁ w hd.t₀) m₁ (hc ▸ m₂) else 0 else 0) := by
      rw [hD_ent, ← mul_assoc, inv_mul_cancel₀ hsc, one_mul]
    rw [hsolve]
    by_cases hc : c₁ = c₂
    · subst hc; by_cases hη : η₁ = η₂
      · subst hη; simp only [↓reduceDIte, ↓reduceIte]
        field_simp [hd.hγ a, hd.hγ (dual a), hd.hγ b, hd.hγ (dual b), hd.hγ c₁, hd.hγ (dual c₁)]
      · simp [hη]
    · simp [hc]
  rw [hMod] at hsq
  ext η₁ η₂
  have hent := congrFun (congrFun hsq ⟨c, n₁, η₁⟩) ⟨c, n₂, η₂⟩
  rw [Matrix.mul_apply] at hent
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, fusPivotalPhiMat, ↓reduceDIte] at hent
  rw [Finset.sum_eq_single c (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)] at hent
  simp only [↓reduceDIte] at hent
  have hLHS_f : (∑ m : Fin (M c w hd.t₀), ∑ η : Fin (Nf a b c),
      Gc n₁ m * doubleDualPhi hd.hN F a b c η₁ η *
        (Gc m n₂ * doubleDualPhi hd.hN F a b c η η₂)) =
      (Gc *ₘ Gc) n₁ n₂ * (doubleDualPhi hd.hN F a b c *ₘ doubleDualPhi hd.hN F a b c) η₁ η₂ := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hLHS_f] at hent
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  apply mul_left_cancel₀ hne
  rw [hent]; by_cases hη : η₁ = η₂ <;> simp [hη]; ring

/-- Explicit inverse of `doubleDualPhi`:
`Φ⁻¹ = ((γ_c / γ_{c*}) / ((γ_a / γ_{a*})(γ_b / γ_{b*}))) • Φ`. -/
def doubleDualPhiInv (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a b c : Fin r) :
    Matrix (Fin (Nf a b c)) (Fin (Nf a b c)) ℂ :=
  ((hd.γ a * (hd.γ (dual a))⁻¹) * (hd.γ b * (hd.γ (dual b))⁻¹) *
    (hd.γ c * (hd.γ (dual c))⁻¹)⁻¹)⁻¹ • doubleDualPhi hd.hN F a b c

theorem doubleDualPhi_mul_inv (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a b c : Fin r) :
    doubleDualPhi hd.hN F a b c *ₘ hd.doubleDualPhiInv a b c = 1 := by
  dsimp only [doubleDualPhiInv]
  rw [Matrix.mul_smul, hd.doubleDualPhi_sq, smul_smul, inv_mul_cancel₀, one_smul]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hd.hγ _) (inv_ne_zero (hd.hγ _)))
    (mul_ne_zero (hd.hγ _) (inv_ne_zero (hd.hγ _))))
    (inv_ne_zero (mul_ne_zero (hd.hγ _) (inv_ne_zero (hd.hγ _))))

theorem doubleDualPhiInv_mul (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a b c : Fin r) :
    hd.doubleDualPhiInv a b c *ₘ doubleDualPhi hd.hN F a b c = 1 := by
  dsimp only [doubleDualPhiInv]
  rw [Matrix.smul_mul, hd.doubleDualPhi_sq, smul_smul, inv_mul_cancel₀, one_smul]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hd.hγ _) (inv_ne_zero (hd.hγ _)))
    (mul_ne_zero (hd.hγ _) (inv_ne_zero (hd.hγ _))))
    (inv_ne_zero (mul_ne_zero (hd.hγ _) (inv_ne_zero (hd.hγ _))))

end MultiBlockWeakHopfData
end MPSTensor.MPOSymmetry
