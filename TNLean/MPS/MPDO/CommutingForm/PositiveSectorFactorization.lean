/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorFactorization
public import TNLean.MPS.Operator.Simple.CommutingForm
public import TNLean.MPS.MPDO.CommutingForm.EtaEdgeSplitting
public import TNLean.MPS.MPDO.CommutingForm.EtaSectorFamily
import TNLean.MPS.Operator.PhysicalSector.CommutingBondEtaDecomposition
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalIsometricEmbedding
import TNLean.MPS.FundamentalTheorem.PhysicalSupport.PhysicalSupportProductTransport

/-!
# A commuting form gives a positive physical-sector factorization

Let `K` be an injective tensor whose closed operators are, up to positive scalars, products of the
translates of one positive commuting bond. In the coordinates that split the bond, the letters of
`K` have rank at most one and the contraction of two neighbouring letters is a multiple of the bond
weight, the multiple depending only on the two sectors. Its product around every ring of a given
length is the same. Comparing the rings with four and with five sites through a fixed sector, the
multiple is a positive constant times a ratio of one number for each sector, and these numbers are
absorbed into the letters. So `K` itself has a physical-sector factorization with positive
neighboring operators (`MPOTensor.CommutingForm.exists_posSemidef_physicalSectorFactorization`).

Source: arXiv:1606.00608, Appendix C.2, equations `AppUkU=rl` and `sigmaNK2`, lines 1381--1388 and
1581--1605.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker
open ManyBody MPOTensor.PhysicalSectorFactorization

namespace MPOTensor

variable {d D : ℕ}

namespace FourCycle

variable {K : ℕ} (dl dr : Fin K → ℕ) (e : Matrix.EtaSiteIndex K dl dr ≃ Fin d)
  (η : (q h : Fin K) → Matrix (Matrix.EtaEdgeIndex dl dr q h) (Matrix.EtaEdgeIndex dl dr q h) ℂ)

/-- **Positive normalization of the letters.** If the operators of an injective tensor on four and
on five sites are positive multiples of products of cyclic edge weights, then its letters are
products of a column and a row vector depending on one half of the letter each, and contracting two
neighbouring letters gives the edge weight times a nonnegative number depending only on the two
labels.

Used for arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines 1597--1619. -/
private theorem exists_normalized_letters (A : MPOTensor d D) (hA : Kraus.IsInjective A)
    {c₄ c₅ : ℝ} (hc₄ : 0 < c₄) (hc₅ : 0 < c₅)
    (h₄ : mpo A 4 = (c₄ : ℂ) • mpo (cyclicEdgeWeightTensor (etaCyclicEdgeWeight dl dr e η)) 4)
    (h₅ : mpo A 5 = (c₅ : ℂ) • mpo (cyclicEdgeWeightTensor (etaCyclicEdgeWeight dl dr e η)) 5) :
    ∃ L R : Fin d × Fin d → Fin D → ℂ,
      (∀ a, A a = Matrix.vecMulVec (L a) (R a)) ∧
      (∀ a, (etaSplitting dl dr e η).lab a = none → A a = 0) ∧
      (∀ a a', (etaSplitting dl dr e η).lab a = (etaSplitting dl dr e η).lab a' →
        L ((etaSplitting dl dr e η).mix a a') = L a' ∧
          R ((etaSplitting dl dr e η).mix a a') = R a) ∧
      ∀ k h, ∃ t : ℝ, 0 ≤ t ∧ ∀ a b, (etaSplitting dl dr e η).lab a = some k →
        (etaSplitting dl dr e η).lab b = some h →
          R a ⬝ᵥ L b = (t : ℂ) * (etaSplitting dl dr e η).W a b := by
  classical
  have hspan : MPSTensor.WordTupleSpanTop (fun _ : Fin 1 ↦ A) 1 :=
    MPSTensor.wordTupleSpanTop_const_of_isNBlkInjective
      (Kraus.isNBlkInjective_one_of_isInjective hA)
  have hc₄' : (c₄ : ℂ) ≠ 0 := by exact_mod_cast hc₄.ne'
  have hc₅' : (c₅ : ℂ) ≠ 0 := by exact_mod_cast hc₅.ne'
  have hE : (etaSplitting dl dr e η).Closes (fun _ : Fin 1 ↦ (c₄ : ℂ)⁻¹) fun _ ↦ A := by
    refine closes_of_four dl dr e η ?_
    rw [Fin.sum_univ_one, h₄, smul_smul, inv_mul_cancel₀ hc₄', one_smul]
  obtain ⟨L', R', t', hLR', ht', hnone, hmix', hdot'⟩ :=
    exists_edge_factorization _ (fun _ ↦ inv_ne_zero hc₄') hE hspan
  let E := etaSplitting dl dr e η
  let L := L' 0
  let R := R' 0
  have hLR (a) : A a = Matrix.vecMulVec (L a) (R a) := hLR' 0 a
  have hmix (a a') (h : E.lab a = E.lab a') : L (E.mix a a') = L a' ∧ R (E.mix a a') = R a :=
    hmix' 0 a a' h
  have cycle₄ (a b c f) : (R a ⬝ᵥ L b) * (R b ⬝ᵥ L c) * (R c ⬝ᵥ L f) * (R f ⬝ᵥ L a) =
      c₄ * (E.W a b * E.W b c * E.W c f * E.W f a) := by
    have h := congrFun (congrFun h₄ ![a.1, b.1, c.1, f.1]) ![a.2, b.2, c.2, f.2]
    rw [mpo_apply_of_vecMulVec A L R hLR, Matrix.smul_apply, mpo_cyclicEdgeWeightTensor,
      Fin.prod_univ_four, Fin.prod_univ_four] at h
    exact h
  have cycle₅ (a b c f g) :
      (R a ⬝ᵥ L b) * (R b ⬝ᵥ L c) * (R c ⬝ᵥ L f) * (R f ⬝ᵥ L g) * (R g ⬝ᵥ L a) =
        c₅ * (E.W a b * E.W b c * E.W c f * E.W f g * E.W g a) := by
    have h := congrFun (congrFun h₅ ![a.1, b.1, c.1, f.1, g.1]) ![a.2, b.2, c.2, f.2, g.2]
    rw [mpo_apply_of_vecMulVec A L R hLR, Matrix.smul_apply, mpo_cyclicEdgeWeightTensor,
      Fin.prod_univ_five, Fin.prod_univ_five] at h
    exact h
  have hbetween {a b} (ha : A a ≠ 0) (hb : A b ≠ 0) :
      ∃ c, (R a ⬝ᵥ L c) * (R c ⬝ᵥ L b) ≠ 0 := by
    obtain ⟨c, hc⟩ := exists_dotProduct_mulVec_ne_zero hspan 0 (u := R a) (v := L b)
      (fun h ↦ ha (by rw [hLR, h, Matrix.vecMulVec_zero]))
      (fun h ↦ hb (by rw [hLR, h, Matrix.zero_vecMulVec]))
    refine ⟨c, fun h ↦ hc ?_⟩
    rw [hLR, Matrix.vecMulVec_mulVec, dotProduct_smul]
    simpa [mul_comm] using h
  -- one number for each label: the ratio of the contractions to the weights along a path of length
  -- two from a fixed letter
  obtain ⟨v, hv, hedge⟩ : ∃ v : Option (Fin K) → ℂ, (∀ k, v k ≠ 0) ∧ ∀ a b a₀ b₀,
      A a₀ ≠ 0 → A b₀ ≠ 0 → E.lab a = E.lab a₀ → E.lab b = E.lab b₀ →
        R a ⬝ᵥ L b = c₅ / c₄ * (v (E.lab b) / v (E.lab a)) * E.W a b := by
    by_cases hzero : ∃ o, A o ≠ 0
    swap
    · exact ⟨1, fun _ ↦ one_ne_zero, fun _ _ a₀ _ h ↦ (hzero ⟨a₀, h⟩).elim⟩
    obtain ⟨o, ho⟩ := hzero
    let S (k : Option (Fin K)) := ∃ a₀, A a₀ ≠ 0 ∧ E.lab a₀ = k
    have hS (k) (hk : S k) : ∃ a₀ c c', E.lab a₀ = k ∧ (R o ⬝ᵥ L c) * (R c ⬝ᵥ L a₀) ≠ 0 ∧
        (R a₀ ⬝ᵥ L c') * (R c' ⬝ᵥ L o) ≠ 0 := by
      obtain ⟨a₀, ha₀, hk⟩ := hk
      obtain ⟨c, hc⟩ := hbetween ho ha₀
      obtain ⟨c', hc'⟩ := hbetween ha₀ ho
      exact ⟨a₀, c, c', hk, hc, hc'⟩
    have : Nonempty (Fin d × Fin d) := ⟨o⟩
    choose! α γ γ' hα hγ hγ' using hS
    have hprod (k) (hk : S k) : E.W o (γ k) * E.W (γ k) (α k) ≠ 0 ∧
        E.W (α k) (γ' k) * E.W (γ' k) o ≠ 0 := by
      have h := cycle₄ o (γ k) (α k) (γ' k)
      have h0 := mul_ne_zero (hγ k hk) (hγ' k hk)
      rw [← mul_assoc, h] at h0
      constructor <;> intro h1 <;> apply h0
      · rw [h1]; ring
      · rw [mul_assoc (E.W o (γ k) * _), h1]; ring
    refine ⟨fun k ↦ if S k then (R o ⬝ᵥ L (γ k)) * (R (γ k) ⬝ᵥ L (α k)) /
      (E.W o (γ k) * E.W (γ k) (α k)) else 1, fun k ↦ ?_, fun a b a₀ b₀ ha₀ hb₀ ha hb ↦ ?_⟩
    · dsimp only
      split_ifs with hk
      · exact div_ne_zero (hγ k hk) (hprod k hk).1
      · exact one_ne_zero
    have hk : S (E.lab a) := ⟨a₀, ha₀, ha.symm⟩
    have hh : S (E.lab b) := ⟨b₀, hb₀, hb.symm⟩
    simp only [ite_eq_left hk, ite_eq_left hh]
    have h₁ := cycle₅ o (γ (E.lab a)) (E.mix a (α (E.lab a))) (E.mix (α (E.lab b)) b)
      (γ' (E.lab b))
    have h₂ := cycle₄ o (γ (E.lab b)) (α (E.lab b)) (γ' (E.lab b))
    have hma := (hα _ hk).symm
    have hmb := hα _ hh
    rw [(hmix _ _ hma).1, (hmix _ _ hma).2, (hmix _ _ hmb).1, (hmix _ _ hmb).2,
      E.mix_left _ _ _ hma, E.mix_right _ _ _ hma, E.mix_left _ _ _ hmb,
      E.mix_right _ _ _ hmb] at h₁
    have h3 := hγ _ hk
    have h4 := hγ' _ hh
    have h5 := (hprod _ hk).1
    have h6 := (hprod _ hh).1
    have alg {p q p' q' r r' x w : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (hq' : q' ≠ 0) (hr : r ≠ 0)
        (h₁ : p * x * r = c₅ * (q * w * r')) (h₂ : p' * r = c₄ * (q' * r')) :
        x = c₅ / c₄ * (p' / q' / (p / q)) * w := by
      field_simp
      refine mul_right_cancel₀ hr ?_
      linear_combination (c₄ : ℂ) * q' * h₁ - c₅ * q * w * h₂
    exact alg (r' := E.W (α (E.lab b)) (γ' (E.lab b)) * E.W (γ' (E.lab b)) o) h3 h5 h6 h4
      (by linear_combination h₁) (by linear_combination h₂)
  refine ⟨fun a ↦ (v (E.lab a))⁻¹ • L a, fun a ↦ v (E.lab a) • R a, fun a ↦ ?_,
    fun a ha ↦ by rw [hLR' 0 a, (hnone 0 a ha).1, Matrix.zero_vecMulVec], fun a a' h ↦ ?_,
    fun k h ↦ ?_⟩
  · rw [hLR, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul, mul_inv_cancel₀ (hv _),
      one_smul]
  · have hm := E.lab_mix a a' h
    change (v (E.lab (E.mix a a')))⁻¹ • L (E.mix a a') = _ ∧
      v (E.lab (E.mix a a')) • R (E.mix a a') = _
    rw [(hmix a a' h).1, (hmix a a' h).2, hm]
    exact ⟨by rw [show E.lab a = E.lab a' from h], rfl⟩
  · by_cases hk : Active E (fun _ : Fin 1 ↦ A) 0 k ∧ Active E (fun _ : Fin 1 ↦ A) 0 h
    · obtain ⟨⟨a₀, ha₀, hA₀⟩, b₀, hb₀, hB₀⟩ := hk
      refine ⟨c₅ / c₄, (div_pos hc₅ hc₄).le, fun a b ha hb ↦ ?_⟩
      change (v (E.lab a) • R a) ⬝ᵥ ((v (E.lab b))⁻¹ • L b) = _ * E.W a b
      rw [smul_dotProduct, dotProduct_smul, hedge a b a₀ b₀ hA₀ hB₀ (ha.trans ha₀.symm)
        (hb.trans hb₀.symm), smul_eq_mul, smul_eq_mul, Complex.ofReal_div]
      field_simp [hv (E.lab a), hv (E.lab b)]
    · refine ⟨0, le_rfl, fun a b ha hb ↦ ?_⟩
      change (v (E.lab a) • R a) ⬝ᵥ ((v (E.lab b))⁻¹ • L b) = _
      rw [smul_dotProduct, dotProduct_smul, show R a ⬝ᵥ L b = _ from hdot' 0 a b k h ha hb,
        ht' 0 k h (not_and_or.mp hk)]
      simp

end FourCycle

open FourCycle in
/-- **A commuting form gives a positive physical-sector factorization.** An injective tensor whose
closed operators are positive multiples of the products of one positive commuting bond has a
physical-sector factorization with positive semidefinite neighboring operators.

Source: arXiv:1606.00608, Appendix C.2, equations `AppUkU=rl` and `sigmaNK2`, lines 1381--1388 and
1581--1605. -/
theorem CommutingForm.exists_posSemidef_physicalSectorFactorization {K : MPOTensor d D}
    (data : CommutingForm K) (hK : Kraus.IsInjective K) :
    ∃ F : PhysicalSectorFactorization K, ∀ k h, (F.neighboringOperator k h).PosSemidef := by
  classical
  obtain ⟨m, dl, dr, e, U, η, hUmem, hdl, hdr, hη, hdec⟩ :=
    data.toCommutingBond.exists_positive_eta_pairBond_decomposition
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hUmem
  have hU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUmem
  have hV : (Uᴴ)ᴴ * Uᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  have hV' : Uᴴ * (Uᴴ)ᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  let A := changePhysicalBasis Uᴴ K
  have hA : Kraus.IsInjective A := (isInjective_changePhysicalBasis_iff _ hV K).2 hK
  have hmpo (N : ℕ) (hN : 2 ≤ N) : ∃ c : ℝ, 0 < c ∧ mpo A N =
      (c : ℂ) • mpo (cyclicEdgeWeightTensor (etaCyclicEdgeWeight dl dr e η)) N := by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨c, hc, h⟩ := data.realizes_mpo N hN
    refine ⟨c, hc, ?_⟩
    rw [← singleKrausMap_piKronecker_mpo, h, map_smul]
    congr 1
    refine (singleKrausMap_bondProduct_of_unitary Uᴴ hV hV' hN data.bond).trans ?_
    simp only [singleKrausMap_sitewise_conjTranspose_two_eq]
    apply (Matrix.reindex (Matrix.etaCyclicEdgeEquiv dl dr e)
      (Matrix.etaCyclicEdgeEquiv dl dr e)).injective
    rw [reindex_mpo_cyclicEdgeWeightTensor_etaCyclicEdgeWeight]
    exact reindex_product_placeAlong_ringWindow_of_etaPair_decomposition _ dl dr e η _ hdec
  obtain ⟨c₄, hc₄, h₄⟩ := hmpo 4 (by decide)
  obtain ⟨c₅, hc₅, h₅⟩ := hmpo 5 (by decide)
  obtain ⟨L, R, hLR, hnone, hmix, hdot⟩ := exists_normalized_letters dl dr e η A hA hc₄ hc₅ h₄ h₅
  let ltr (k : Fin m) (r r' : Fin (dr k)) (l l' : Fin (dl k)) : Fin d × Fin d :=
    (e ⟨k, r, l⟩, e ⟨k, r', l'⟩)
  have hlab (k r r' l l') : (etaSplitting dl dr e η).lab (ltr k r r' l l') = some k := by
    simp [etaSplitting, ltr, siteLabel]
  have hltr (k r r' l l' r₁ r₁' l₁ l₁') : (etaSplitting dl dr e η).mix (ltr k r r' l l')
      (ltr k r₁ r₁' l₁ l₁') = ltr k r r' l₁ l₁' := by
    have hglue (r r₁ : Fin (dr k)) (l l₁ : Fin (dl k)) :
        glueIndex (dl := dl) (dr := dr) ⟨k, (r, l)⟩ ⟨k, (r₁, l₁)⟩ = ⟨k, (r, l₁)⟩ := by
      simp [glueIndex]
    simp [etaSplitting, ltr, mixSite, hglue]
  have hW (k h r r' l l' r₁ r₁' l₁ l₁') : (etaSplitting dl dr e η).W (ltr k r r' l l')
      (ltr h r₁ r₁' l₁ l₁') = η k h (r, l₁) (r', l₁') := by
    change indexWeight dl dr η (e.symm (e _)) (e.symm (e _)) (e.symm (e _)) (e.symm (e _)) = _
    simp only [Equiv.symm_apply_apply]
    exact Matrix.blockDiagonal'_apply_eq (fun qh : Fin m × Fin m ↦ η qh.1 qh.2) (k, h) (r, l₁)
      (r', l₁')
  have hL (k r r' l l' r₁ r₁') : L (ltr k r r' l l') = L (ltr k r₁ r₁' l l') := by
    have h := (hmix (ltr k r r' l l') (ltr k r₁ r₁' l l') (by rw [hlab, hlab])).1
    rwa [hltr] at h
  have hR (k r r' l l' l₁ l₁') : R (ltr k r r' l l') = R (ltr k r r' l₁ l₁') := by
    have h := (hmix (ltr k r r' l l') (ltr k r r' l₁ l₁') (by rw [hlab, hlab])).2
    rw [hltr] at h
    exact h.symm
  let l₀ k : Fin (dl k) := ⟨0, hdl k⟩
  let r₀ k : Fin (dr k) := ⟨0, hdr k⟩
  let F : PhysicalSectorFactorization K := {
    sectorCount := m
    leftDim := dl
    rightDim := dr
    leftDim_pos := hdl
    rightDim_pos := hdr
    sectorEquiv := e.symm.trans (Equiv.sigmaCongrRight fun _ ↦ Equiv.prodComm _ _)
    physicalIsometry := Uᴴ
    physicalIsometry_isometry := hV
    leftTensor := fun k β ↦ Matrix.of fun l l' ↦ L (ltr k (r₀ k) (r₀ k) l l') β
    rightTensor := fun k α ↦ Matrix.of fun r r' ↦ R (ltr k r r' (l₀ k) (l₀ k)) α
    factorization := by
      intro β α
      ext ⟨k, l, r⟩ ⟨k', l', r'⟩
      change A (e ⟨k, r, l⟩, e ⟨k', r', l'⟩) β α = _
      by_cases hk : k = k'
      · subst hk
        rw [Matrix.blockDiagonal'_apply_eq, hLR, Matrix.vecMulVec_apply]
        change L (ltr k r r' l l') β * R (ltr k r r' l l') α = _
        rw [hL k r r' l l' (r₀ k) (r₀ k), hR k r r' l l' (l₀ k) (l₀ k)]
        rfl
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk,
          hnone _ (by simp [etaSplitting, siteLabel, hk])]
        rfl }
  refine ⟨F, fun k h ↦ ?_⟩
  obtain ⟨t, ht, hdot⟩ := hdot k h
  have : F.neighboringOperator k h = (t : ℂ) • η k h := by
    ext x y
    rw [neighboringOperator_apply]
    exact (hdot (ltr k x.1 y.1 (l₀ k) (l₀ k)) (ltr h (r₀ h) (r₀ h) x.2 y.2) (hlab ..)
      (hlab ..)).trans (congrArg _ (hW ..))
  rw [this]
  exact (hη k h).smul (by exact_mod_cast ht)

end MPOTensor
