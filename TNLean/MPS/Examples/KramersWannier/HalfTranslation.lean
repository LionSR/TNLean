/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.TranslationFusion
public import TNLean.MPS.MPU.CanonicalForm.PhysicalAncilla
public import TNLean.MPS.MPU.CanonicalForm.TensorProduct
import TNLean.MPS.Operator.PairAlphabet

/-!
# Translating half of a pair of registers

The half translation sends the row configuration `(a,b)` to the column configuration
`(b,T a)`. Thus two successive applications give one translation of the pair.
The local tensor has bond dimension `m` on a site of dimension `m * m`.
-/

@[expose] public section

noncomputable section

open MPTensor MPSTensor
open scoped Matrix Kronecker

namespace MPOTensor

variable {m d D L : ℕ}

/-- The local half translation, with letters `δ_{b,c} |a⟩⟨d|`. -/
def halfTranslationTensor (m : ℕ) : MPOTensor (m * m) m :=
  fun ij => if ij.1.modNat = ij.2.divNat then
    Matrix.single ij.1.divNat ij.2.modNat 1 else 0

private def halfRotate (m L : ℕ) : Equiv.Perm (Fin L → Fin (m * m)) :=
  (finTupleProdEquiv L m m).trans ((Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (rotateConfig L m)).trans (finTupleProdEquiv L m m).symm))

private theorem perm_entry {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (a b : α) :
    p.permMatrix ℂ a b = if p a = b then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private theorem mpo_halfTranslationTensor (hL : 0 < L) :
    mpo (halfTranslationTensor m) L = (halfRotate m L).permMatrix ℂ := by
  have : NeZero L := ⟨hL.ne'⟩
  ext σ τ
  have hrot : ∀ v : Fin L, finRotate L v = v + 1 := fun v => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    simp
  have hr (v : Fin L) : halfRotate m L σ v =
      finProdFinEquiv ((σ v).modNat, (σ (v + 1)).divNat) := by rw [← hrot]; rfl
  rw [mpo_apply_eq_trace_kraus_evalWord, trace_evalWord_eq_sum_cyclic,
    Fintype.sum_eq_single (fun v => (σ v).divNat) fun g hg => ?_, perm_entry]
  · split_ifs with he
    · exact Finset.prod_eq_one fun v _ => by simp [halfTranslationTensor, ← he, hr]
    · obtain ⟨v, hv⟩ := Function.ne_iff.mp he
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      rw [hr] at hv
      have hn : ¬ ((σ v).modNat = (τ v).divNat ∧ (σ (v + 1)).divNat = (τ v).modNat) :=
        fun h => hv (finProdFinEquiv.symm.injective (by simp [h.1, h.2]))
      by_cases ha : (σ v).modNat = (τ v).divNat
      · have hb := mt (And.intro ha) hn
        simp [halfTranslationTensor, ha, Ne.symm hb]
      · simp [halfTranslationTensor, ha]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hg
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    by_cases ha : (σ v).modNat = (τ v).divNat <;>
      simp [halfTranslationTensor, ha, Ne.symm hv]

theorem isMPUPos_halfTranslationTensor (m : ℕ) : IsMPUPos (halfTranslationTensor m) := by
  intro L hL
  rw [mpo_halfTranslationTensor hL]
  exact Equiv.Perm.permMatrix_mem_unitaryGroup _

/-- Two half translations give exactly the full translation, on every nonempty chain. -/
theorem halfTranslation_mul_self (hL : 0 < L) :
    mpo (halfTranslationTensor m) L * mpo (halfTranslationTensor m) L =
      translation (m * m) L 1 := by
  rw [mpo_halfTranslationTensor hL, ← Matrix.permMatrix_mul, translation, zpow_one]
  congr 1
  apply Equiv.ext
  intro σ
  funext v
  change halfRotate m L (halfRotate m L σ) v = σ (finRotate L v)
  have hr (τ : Fin L → Fin (m * m)) (k : Fin L) :
      halfRotate m L τ k = finProdFinEquiv ((τ k).modNat, (τ (finRotate L k)).divNat) := rfl
  rw [hr, hr, hr]
  simp only [finProdFinEquiv_modNat, finProdFinEquiv_divNat]
  exact finProdFinEquiv.apply_symm_apply _

/-- The Kronecker product in sitewise register coordinates, as in `mpo_tensorProduct`. -/
def registerProduct (A : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ)
    (B : Matrix (Fin L → Fin m) (Fin L → Fin m) ℂ) :
    Matrix (Fin L → Fin (d * m)) (Fin L → Fin (d * m)) ℂ :=
  Matrix.reindex (finTupleProdEquiv L d m).symm (finTupleProdEquiv L d m).symm (A ⊗ₖ B)

variable {A C : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ}
  {B F : Matrix (Fin L → Fin m) (Fin L → Fin m) ℂ}

theorem registerProduct_mul :
    registerProduct A B * registerProduct C F = registerProduct (A * C) (B * F) := by
  unfold registerProduct
  rw [← Matrix.coe_reindexRingEquiv ℂ _, ← map_mul, Matrix.mul_kronecker_mul]

theorem registerProduct_conjTranspose :
    (registerProduct A B)ᴴ = registerProduct Aᴴ Bᴴ := by
  rw [registerProduct, Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker]
  rfl

theorem registerProduct_one :
    registerProduct (d := d) (m := m) (L := L) 1 1 = 1 := by
  rw [registerProduct, Matrix.one_kronecker_one, ← Matrix.coe_reindexRingEquiv ℂ _, map_one]

theorem registerProduct_sum {ι : Type*} [Fintype ι]
    (f : ι → Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    registerProduct (∑ i, f i) B = ∑ i, registerProduct (f i) B := by
  ext σ τ
  simp only [registerProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Translating two registers together is the translation of the whole site. -/
theorem registerProduct_translation (k : ℤ) :
    registerProduct (translation d L k) (translation m L k) = translation (d * m) L k := by
  have h1 : registerProduct (translation d L 1) (translation m L 1) =
      translation (d * m) L 1 := by
    ext σ τ
    simp only [registerProduct, translation, zpow_one, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Matrix.kroneckerMap_apply, perm_entry]
    have he : rotateConfig L (d * m) σ = τ ↔
        rotateConfig L d (finTupleProdEquiv L d m σ).1 = (finTupleProdEquiv L d m τ).1 ∧
        rotateConfig L m (finTupleProdEquiv L d m σ).2 = (finTupleProdEquiv L d m τ).2 := by
      rw [← (finTupleProdEquiv L d m).injective.eq_iff, Prod.mk.injEq]
      rfl
    simp only [he, ite_and, ite_mul, one_mul, zero_mul]
  induction k using Int.induction_on with
  | zero => simp [registerProduct_one]
  | succ k ih => rw [translation_add, translation_add, translation_add, ← registerProduct_mul,
      ih, h1]
  | pred k ih =>
    rw [sub_eq_add_neg, translation_add, translation_add, translation_add, ← registerProduct_mul,
      ih, ← conjTranspose_translation 1, ← conjTranspose_translation 1,
      ← registerProduct_conjTranspose, h1, conjTranspose_translation]

end MPOTensor
