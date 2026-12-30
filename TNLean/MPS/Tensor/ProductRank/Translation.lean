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
at every site by the same covector. The empty test saves one site. At most \(2(r-1)^2\)
translations send a separating set \(A\) into contact with \(A\cup B\).
One disjoint translate supplies a second separating set, which transfers
to any translated expansion by a square matrix of test evaluations.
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

private theorem disjoint_shift (ha : A.card ≤ K) (hb : B.card ≤ K) (hN : 2 * K ^ 2 < N) :
    ∃ s : Fin N, Disjoint (A ∪ B) (A.image (· + s)) := by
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
  have hlt : bad.card < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hbound.trans_lt hN
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨s, hgood s hs⟩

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
    (hN : 2 * (Fintype.card I - 1) ^ 2 < N) :
    ∃ e : Equiv.Perm I, ∀ i, c (e i) = c i ∧ ∀ t, v (e i) t = v i (t + 1) := by
  obtain ⟨A, hA, ha⟩ := h.exists_separating
  obtain ⟨B, hab, hB, hb⟩ := exists_small_readings v Aᶜ
  obtain ⟨s, hs⟩ := disjoint_shift hA hB hN
  have hd := Finset.subset_compl_iff_disjoint_left.mp hab
  obtain ⟨e, he⟩ := (h.agree_shift hv hti s).matching h ha hb hd (ha.shift s) hs
  have hc : Separates v (A.image (· + s)) := by
    intro i
    obtain ⟨g, hg, hgi, hgj⟩ := ha.shift s (e.symm i)
    refine ⟨g, hg, ?_, ?_⟩
    · rwa [← (he (e.symm i)).2, Equiv.apply_symm_apply] at hgi
    intro j hj
    have hne := e.symm.injective.ne hj
    simpa only [← (he (e.symm j)).2, Equiv.apply_symm_apply] using hgj _ hne
  have h1 := h.agree_shift hv hti (-1)
  obtain ⟨p, hp⟩ := h1.matching h ha hb hd
    (h1.separates h ha hc (Finset.disjoint_union_left.mp hs).1) hs
  refine ⟨p, fun i ↦ ⟨(hp i).1, fun t ↦ ?_⟩⟩
  rw [(hp i).2]
  simp [shifted]

end MPSTensor.ProductRank
