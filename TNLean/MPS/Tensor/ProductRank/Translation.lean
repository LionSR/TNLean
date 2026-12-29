/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.Tensor.ProductRank.Matching
public import TNLean.MPS.Tensor.VaryingBond.VaryingBondOBC

/-!
# Translation permutes the terms of a short product decomposition

Let a cyclic state have a minimal decomposition with \(r\) terms, normalized
at every site by the same covector. At most \(2r^2\) translations send a
separating set \(A\) into contact with the two sets \(A\cup B\) of the
matching criterion. For \(N>4r^2\) two consecutive translations therefore
permute the terms. Taking their quotient gives the one-site translation.
-/

@[expose] public section

noncomputable section

namespace MPSTensor.ProductRank

variable {d N K : ℕ} {I : Type}

variable [NeZero N] {A B : Finset (Fin N)} {v : I → Factors N d}

private def shifted (s : Fin N) (v : I → Factors N d) (i : I) : Factors N d :=
  fun t ↦ v i (t - s)

private theorem Separates.shift (h : Separates v A) (s : Fin N) :
    Separates (shifted s v) (A.image (· + s)) := by
  let T := LinearMap.funLeft ℂ ℂ (fun x : Factors N d ↦ fun t ↦ x (t + s))
  have hh : tests d A ≤ (tests d (A.image (· + s))).comap T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨U, hu, σ, rfl⟩
    refine Submodule.subset_span ⟨U.image (· + s), Finset.image_mono _ hu,
      fun t ↦ σ (t - s), ?_⟩
    funext x
    change (∏ t ∈ U, x (t + s) (σ t)) = _
    rw [monomial, Finset.prod_image (add_left_injective s).injOn]
    simp
  intro i
  obtain ⟨g, hg, hgi, hgj⟩ := h i
  have he (k) : T g (shifted s v k) = g (v k) := by
    change g (fun t ↦ v k (t + s - s)) = _
    simp
  exact ⟨T g, hh hg, (he i).trans hgi, fun j hj ↦ (he j).trans (hgj j hj)⟩

private theorem consecutive (ha : A.card ≤ K) (hb : B.card ≤ K) (hN : 4 * K ^ 2 < N) :
    ∃ s : Fin N, Disjoint (A ∪ B) (A.image (· + s)) ∧
      Disjoint (A ∪ B) (A.image (· + (s + 1))) := by
  let U := A ∪ B
  let bad := (U ×ˢ A).image fun x ↦ x.1 - x.2
  have hbound : bad.card ≤ 2 * K ^ 2 := by
    have hu : U.card ≤ K + K := (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb)
    exact Finset.card_image_le.trans (by
      rw [Finset.card_product, show 2 * K ^ 2 = (K + K) * K by ring]
      exact Nat.mul_le_mul hu ha)
  have hgood (s : Fin N) (hs : s ∉ bad) : Disjoint U (A.image (· + s)) := by
    refine Finset.disjoint_left.mpr fun t ht hmem ↦ hs ?_
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hmem
    exact Finset.mem_image.mpr ⟨(a + s, a), Finset.mem_product.mpr ⟨ht, ha'⟩, by simp⟩
  have hlt : (bad ∪ bad.image (· - 1)).card < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hbound (Finset.card_image_le.trans hbound))) (by omega)
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨s, hgood s (fun h ↦ hs (Finset.mem_union_left _ h)), hgood _ ?_⟩
  exact fun h ↦ hs (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s + 1, h, by simp⟩))

variable [Fintype I] {ψ : (Fin N → Fin d) → ℂ} {c : I → ℂ} {l : Fin d → ℂ}

private theorem Shortest.agree_shift (h : Shortest ψ c v) (hv : Normalized v l)
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ) (s : Fin N) :
    Agree c v (shifted s v) := by
  refine agree_of_normalized hv (fun i t ↦ hv i (t - s)) fun σ ↦ ?_
  rw [← h.coeff, ← hti s σ, h.coeff]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) ?_
  have he := Equiv.prod_comp (Equiv.addRight s) (fun t ↦ shifted s v i t (σ t))
  simpa [shifted, OBCChainTensor.cyclicTranslateConfig] using he

/-- In a sufficiently short minimal expansion, translating each factor by one
site gives exactly a permutation of the normalized factors and coefficients. -/
theorem Shortest.exists_translation (h : Shortest ψ c v) (hv : Normalized v l)
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ)
    (hN : 4 * Fintype.card I ^ 2 < N) :
    ∃ e : Equiv.Perm I, ∀ i, c (e i) = c i ∧ ∀ t, v (e i) t = v i (t + 1) := by
  obtain ⟨A, hA, ha⟩ := h.exists_separating
  obtain ⟨B, hab, hB, hb⟩ := exists_small_readings v Aᶜ
  obtain ⟨s, hs, hs'⟩ := consecutive hA hB hN
  have hd := Finset.subset_compl_iff_disjoint_left.mp hab
  obtain ⟨e, he⟩ := (h.agree_shift hv hti s).matching h ha hb hd (ha.shift s) hs
  obtain ⟨e', he'⟩ := (h.agree_shift hv hti (s + 1)).matching h ha hb hd (ha.shift _) hs'
  refine ⟨e.trans e'.symm, fun i ↦ ?_⟩
  have h' := he' (e'.symm (e i))
  rw [Equiv.apply_symm_apply] at h'
  refine ⟨h'.1.symm.trans (he i).1, fun t ↦ ?_⟩
  have ht := congrFun (h'.2.symm.trans (he i).2) (t + (s + 1))
  simpa only [Equiv.trans_apply, shifted, add_sub_cancel_right,
    show t + (s + 1) - s = t + 1 by abel] using ht

end MPSTensor.ProductRank
