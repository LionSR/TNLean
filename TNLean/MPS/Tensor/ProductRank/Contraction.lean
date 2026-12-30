/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.ProductRank.Minimal

/-!
# Conditional product sums

Two decompositions with the same normalizing covector agree on all
partial tests. Conditioning on a test that selects one term in the
second decomposition expresses that term as a weighted sum in the first.
-/

@[expose] public section

noncomputable section

namespace MPSTensor.ProductRank

variable {d N K : ℕ} {I : Type}

open Submodule

variable [Fintype I] {ψ : (Fin N → Fin d) → ℂ} {v w : I → Factors N d}
    {c : I → ℂ} {l : Fin d → ℂ} {A B : Finset (Fin N)}

private theorem Normalized.remove (hv : Normalized v l) (c : I → ℂ)
    {t : Fin N} (ht : t ∉ A) (σ : Fin N → Fin d) :
    ∑ a, l a * ∑ i, c i * monomial (insert t A) (Function.update σ t a) (v i) =
      ∑ i, c i * monomial A σ (v i) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he (a) : monomial (insert t A) (Function.update σ t a) (v i) =
      v i t a * monomial A σ (v i) := by
    rw [monomial, Finset.prod_insert ht, Function.update_self]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun s hs ↦ ?_)
    rw [Function.update_of_ne (show s ≠ t by rintro rfl; contradiction)]
  calc
    _ = ∑ a, l a * v i t a * (c i * monomial A σ (v i)) := by
      exact Finset.sum_congr rfl fun a _ ↦ by rw [he]; ring
    _ = _ := by rw [← Finset.sum_mul, hv i t, one_mul]

private theorem monomial_eq (hv : Normalized v l) (hw : Normalized w l)
    (h : ∀ σ : Fin N → Fin d,
      ∑ i, c i * ∏ t, v i t (σ t) = ∑ i, c i * ∏ t, w i t (σ t))
    (S : Finset (Fin N)) (σ : Fin N → Fin d) :
    ∑ i, c i * monomial S σ (v i) = ∑ i, c i * monomial S σ (w i) := by
  suffices ∀ U : Finset (Fin N), ∀ τ : Fin N → Fin d,
      ∑ i, c i * monomial Uᶜ τ (v i) = ∑ i, c i * monomial Uᶜ τ (w i) by
    simpa only [compl_compl] using this Sᶜ σ
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro τ
    rw [Finset.compl_empty]
    exact h τ
  | @insert t U ht ih =>
    intro τ
    have hn : t ∉ (insert t U)ᶜ := by simp
    have he : insert t ((insert t U)ᶜ) = Uᶜ := by
      ext s
      by_cases hs : s = t <;> simp [hs, ht]
    rw [← hv.remove c hn τ, ← hw.remove c hn τ, he]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg (l a * ·) (ih _)

/-- Agreement on arbitrary linear combinations of partial coefficients. -/
def Agree (c : I → ℂ) (v w : I → Factors N d) : Prop :=
  ∀ g ∈ tests d (Finset.univ : Finset (Fin N)), ∑ i, c i * g (v i) = ∑ i, c i * g (w i)

theorem agree_of_normalized (hv : Normalized v l) (hw : Normalized w l)
    (h : ∀ σ : Fin N → Fin d,
      ∑ i, c i * ∏ t, v i t (σ t) = ∑ i, c i * ∏ t, w i t (σ t)) :
    Agree c v w := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, _, σ, rfl⟩ := hg
    exact monomial_eq hv hw h T σ
  | zero => simp
  | add _ _ _ _ ha hb => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, hb]
  | smul a _ _ ha =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (c _) a, ← Finset.mul_sum, ha]

/-- A test selecting a single specified product on a region. -/
def Selects (v : I → Factors N d) (A : Finset (Fin N)) (i : I)
    (g : Factors N d → ℂ) : Prop :=
  g ∈ tests d A ∧ g (v i) = 1 ∧ ∀ j, j ≠ i → g (v j) = 0

def Separates (v : I → Factors N d) (A : Finset (Fin N)) : Prop :=
  ∀ i, ∃ g, Selects v A i g

theorem Shortest.exists_separating (h : Shortest ψ c v) :
    ∃ A : Finset (Fin N), A.card ≤ Fintype.card I - 1 ∧ Separates v A := by
  classical
  obtain ⟨A, _, hA, he⟩ := exists_small_readings v Finset.univ
  refine ⟨A, hA, fun i ↦ ?_⟩
  obtain ⟨g, hg, hg'⟩ := he (h.selector i)
  refine ⟨g, hg, (congrFun hg' i).trans (Pi.single_eq_same i _), fun j hj ↦ ?_⟩
  exact (congrFun hg' j).trans (Pi.single_eq_of_ne hj _)

omit [Fintype I] in
theorem Separates.eq_of_eqOn (h : Separates v A) {i j : I}
    (he : ∀ t ∈ A, v i t = v j t) : i = j := by
  obtain ⟨g, hg, hi, hj⟩ := h i
  by_contra hn
  exact one_ne_zero (hi.symm.trans ((tests_congr hg he).trans (hj j (Ne.symm hn))))

theorem Selects.sum {i : I} {g : Factors N d → ℂ} (hg : Selects v A i g) (b : I → ℂ) :
    ∑ j, b j * g (v j) = b i := by
  rw [Finset.sum_eq_single i, hg.2.1, mul_one]
  · exact fun j _ hj ↦ by rw [hg.2.2 j hj, mul_zero]
  · simp

/-- Insert one test on a disjoint set, keeping the selected term on the right. -/
theorem Agree.condition (h : Agree c v w) {j : I} {g f : Factors N d → ℂ}
    (hg : Selects w B j g) (hf : f ∈ tests d A) (hd : Disjoint A B) :
    ∑ i, c i * f (v i) * g (v i) = c j * f (w j) := by
  have he := h _ (tests_mono (Finset.subset_univ _) (tests_mul hf hg.1 hd))
  simp only [Pi.mul_apply, ← mul_assoc] at he
  exact he.trans (hg.sum (fun i ↦ c i * f (w i)))

end MPSTensor.ProductRank
