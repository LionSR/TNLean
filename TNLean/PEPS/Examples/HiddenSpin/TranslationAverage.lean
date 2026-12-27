/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.ParentComparison
public import TNLean.PEPS.Examples.HiddenSpin.CriticalModels
public import TNLean.PEPS.Graph.Torus.TorusTranslation

/-!
# Averaging the bond forms over translations

For homogeneous incidence weights on a torus, a bound on the total interaction strength
per unit volume suffices in the gap comparison. We translate the variational tests.
The competing parent itself need not be translation invariant.
-/

@[expose] public section

noncomputable section

open ManyBody Matrix
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

namespace TNLean.PEPS.HiddenSpin

section Relabel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
  (p : (ι → Fin q) → ℝ) (f : (ι → Fin q) → ℂ) (π : Equiv.Perm ι)
  (hp : ∀ x, p (x ∘ π.symm) = p x)

omit [Fintype ι] [DecidableEq ι] in
private lemma eraseSite_comp (i : ι) (x y : ι → Fin q) :
    eraseSite (π i) (x ∘ π.symm) = eraseSite (π i) (y ∘ π.symm) ↔
      eraseSite i x = eraseSite i y := by
  rw [eraseSite_eq_iff, eraseSite_eq_iff]
  constructor
  · intro h j hj
    simpa using h (π j) (π.injective.ne hj)
  · intro h j hj
    exact h _ (fun he ↦ hj (π.symm_apply_eq.mp he))

include hp in
theorem resample_comp (i : ι) (x : ι → Fin q) :
    resample p i (fun y ↦ f (y ∘ π.symm)) x = resample p (π i) f (x ∘ π.symm) := by
  let T := π.arrowCongr (Equiv.refl (Fin q))
  simp only [resample, Finset.sum_filter]
  congr 1 <;> exact Fintype.sum_equiv T _ _ fun y ↦ by
    simp only [show T y = y ∘ π.symm from rfl, hp, eraseSite_comp]

include hp in
theorem siteEnergy_comp (i : ι) :
    siteEnergy p (fun y ↦ f (y ∘ π.symm)) i = siteEnergy p f (π i) := by
  let T := π.arrowCongr (Equiv.refl (Fin q))
  exact Fintype.sum_equiv T _ _ fun y ↦ by
    simp only [show T y = y ∘ π.symm from rfl, hp, resample_comp p f π hp]

end Relabel

variable {V α : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q d : ℕ} [Fintype α]

/-- A homogeneous incidence model is invariant under every graph automorphism. -/
theorem edgeWeight_comp (b : α → Fin q → ℝ) (φ : G ≃g G) (x : Edge G → Fin q) :
    edgeWeight (siteWeight G b) (x ∘ (Edge.equiv φ).symm) = edgeWeight (siteWeight G b) x := by
  symm
  refine Fintype.prod_equiv φ.toEquiv _ _ fun v ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  refine Fintype.prod_equiv (IncidentEdge.equiv φ v) _ _ fun j ↦ ?_
  change b a (x j.val) = b a (x ((Edge.equiv φ).symm (Edge.equiv φ j.val)))
  rw [Equiv.symm_apply_apply]

variable {ι : Type*} [Fintype ι] {S : ι → Finset V}
  (Φ : Interaction (fun _ : V ↦ Fin d) S) {k : ℕ}

theorem sum_edgeLoad_le (G : SimpleGraph V) [DecidableRel G.Adj] (hk : ∀ i, (S i).card ≤ k) :
    (∑ e : Edge G, edgeLoad Φ e) ≤ (k : ℝ) ^ 2 * ∑ i, ‖Φ.term i‖ := by
  rw [Finset.mul_sum]
  unfold edgeLoad
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact_mod_cast (card_internal_le (G := G) _).trans (Nat.pow_le_pow_left (hk i) 2)

section Torus

variable {n : ℕ} [NeZero n] [Fact (1 < n)]

/-- The sum along the translation orbit of an edge costs at most twice the full sum.
Count the two ways a translated first endpoint can lie on a given unordered edge. -/
theorem sum_translateEdge_le (D : Edge (torusGraph n n) → ℝ) (hD : ∀ e, 0 ≤ D e)
    (e : Edge (torusGraph n n)) :
    (∑ a : TorusVertex n n, D (Edge.equiv (translate a.1 a.2) e)) ≤ 2 * ∑ j, D j := by
  let g (v : TorusVertex n n) (j : Edge (torusGraph n n)) :=
    (if v = j.val.1 then D j else 0) + (if v = j.val.2 then D j else 0)
  have hg (v j) : 0 ≤ g v j := by unfold g; split_ifs <;> simp [hD]
  let T : Equiv.Perm (TorusVertex n n) := Equiv.addLeft e.val.1
  calc
    _ ≤ ∑ a, ∑ j, g (T a) j := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      let j := Edge.equiv (translate a.1 a.2) e
      refine le_trans ?_ (Finset.single_le_sum (f := g (T a)) (fun j _ ↦ hg _ j)
        (Finset.mem_univ j))
      have he : T a = j.val.1 ∨ T a = j.val.2 := by
        rcases Edge.map_endpoints (translate a.1 a.2) e with h | h
        · exact Or.inl h.1.symm
        · exact Or.inr h.2.symm
      change D j ≤ g _ j
      unfold g
      split_ifs <;> simp_all only [add_zero, zero_add] <;> first | linarith [hD j] | tauto
    _ = _ := by
      rw [Equiv.sum_comp T (fun a ↦ ∑ j, g a j), Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [g, Finset.sum_add_distrib, two_mul]

/-- **Comparison using total strength.** At homogeneous incidence weights, a bound
on the total interaction strength per vertex suffices. Translating the test vectors
removes any need for a bound on the strength near a specified edge. -/
theorem canonicalParent_isGapped_of_total [NeZero q] [Nonempty α]
    (L : (v : TorusVertex n n) → (IncidentEdge (torusGraph n n) v → Fin q) ≃ Fin d)
    (b : α → Fin q → ℝ) (hw : ∀ v t a, 0 < siteWeight (torusGraph n n) b v t a)
    {κ : ℝ} (hκ : 1 ≤ κ)
    (hcond : ∀ v t s, (∑ a, siteWeight (torusGraph n n) b v t a) ≤
      κ * ∑ a, siteWeight (torusGraph n n) b v s a) (hq : 2 ≤ q)
    {S : ι → Finset (TorusVertex n n)} (Φ : Interaction (fun _ : TorusVertex n n ↦ Fin d) S)
    (hk : ∀ i, (S i).card ≤ k) (hk0 : 0 < k)
    {J E δ : ℝ} (hJ : 0 < J) (htot : (∑ i, ‖Φ.term i‖) ≤ J * (n : ℝ) ^ 2)
    (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E δ)
    (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ
      {WithLp.toLp 2 (stateCoeff (tensor L (siteWeight (torusGraph n n) b)))}) :
    IsGapped (canonicalParent (tensor L (siteWeight (torusGraph n n) b))) 0
      (δ / (comparisonCost q k κ * k ^ 2 * J)) := by
  have hG (v : TorusVertex n n) : ∃ z, (torusGraph n n).Adj v z :=
    ⟨_, torusGraph_adj_right v.1 v.2⟩
  let e := Edge.ofAdj (torusGraph_adj_right (0 : ZMod n) (0 : ZMod n))
  rw [canonicalParent_isGapped_iff L hw hG hq e]
  intro f hf
  let p := edgeWeight (siteWeight (torusGraph n n) b)
  let A := ∑ t, p t * ‖f t‖ ^ 2
  let D := siteEnergy p f
  let π (a : TorusVertex n n) := Edge.equiv (translate a.1 a.2)
  let C := comparisonCost q k κ
  have hc : 0 < C := comparisonCost_pos hk0 hκ
  have hD (j) : 0 ≤ D j := siteEnergy_nonneg f (edgeWeight_pos hw) j
  have hload (j : Edge (torusGraph n n)) : 0 ≤ edgeLoad Φ j := by
    unfold edgeLoad
    exact Finset.sum_nonneg fun _ _ ↦ by split <;> simp
  have ha (a : TorusVertex n n) :
      2 * (δ * A) ≤ C * ∑ j, edgeLoad Φ j * D (π a j) := by
    let T := (π a).arrowCongr (Equiv.refl (Fin q))
    have hp (x) : p (x ∘ (π a).symm) = p x := edgeWeight_comp b (translate a.1 a.2) _
    have he (t) : T t = t ∘ (π a).symm := rfl
    have hf' : (∑ x, (p x : ℂ) * f (x ∘ (π a).symm)) = 0 := by
      refine Eq.trans (Fintype.sum_equiv T _ (fun x ↦ (p x : ℂ) * f x) ?_) hf
      intro x
      rw [he, hp]
    have hv : (∑ x, p x * ‖f (x ∘ (π a).symm)‖ ^ 2) = A := by
      exact Fintype.sum_equiv T _ _ fun x ↦ by rw [he, hp]
    have h := gap_le_weighted_edge_energy L hw hκ hcond Φ hH hgap hline hk
      (fun x ↦ f (x ∘ (π a).symm)) hf'
    simp_rw [show edgeWeight (siteWeight (torusGraph n n) b) = p from rfl,
      hv, siteEnergy_comp p f (π a) hp] at h
    exact h
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have ht := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ ha a
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    show Fintype.card (TorusVertex n n) = n * n by
      simp [TorusVertex, Fintype.card_prod, ZMod.card],
    Nat.cast_mul, ← Finset.mul_sum, Finset.sum_comm] at ht
  change δ / (C * k ^ 2 * J) * A ≤ ∑ j, D j
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 * n ^ 2)
  calc
    _ = (n : ℝ) * n * (2 * (δ * A)) := by ring
    _ ≤ _ := ht
    _ ≤ C * ∑ j, edgeLoad Φ j * (2 * ∑ i, D i) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hc.le
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_translateEdge_le D hD j) (hload j)
    _ ≤ C * ((k : ℝ) ^ 2 * (J * n ^ 2) * (2 * ∑ i, D i)) := by
      rw [← Finset.sum_mul]
      have : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ ↦ hD i
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((sum_edgeLoad_le Φ _ hk).trans (mul_le_mul_of_nonneg_left htot (sq_nonneg _)))
        (by positivity)) hc.le
    _ = _ := by ring

end Torus

end TNLean.PEPS.HiddenSpin
