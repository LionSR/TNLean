/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.CanonicalCorrelation
public import TNLean.PEPS.Examples.HiddenSpin.CriticalDepth
public import TNLean.PEPS.Examples.HiddenSpin.TranslationAverage

/-!
# Inverse-square gap bound for exact parents of the critical Ising PEPS

A positive lower bound on the cross moment of two separated, rescaled block
magnetizations and upper bounds on their second moments give a finite bound
of order `n⁻²`. See `docs/new-results/hidden-spin-peps.md` for the external
classical estimates. Neither positivity nor translation invariance is required
of the individual terms of the competing Hamiltonian.
-/

@[expose] public section

noncomputable section

open ManyBody Matrix
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

namespace TNLean.PEPS.HiddenSpin

open ManyBody.Ferromagnet.SpinModel (isingSpin)

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

private theorem incident_card_four (v : TorusVertex n n) :
    Fintype.card (IncidentEdge (torusGraph n n) v) = 4 :=
  (Fintype.card_congr (torusIncidentLegEquiv v).symm).trans (Fintype.card_fin 4)

/-- An incidence factor ratio at most `b` gives a site weight ratio at most `b⁴`. -/
theorem siteWeight_sum_le {q : ℕ} {α : Type*} [Fintype α] {p : α → Fin q → ℝ}
    (hp : ∀ a t, 0 < p a t) {b : ℝ} (hb : ∀ a t s, p a t ≤ b * p a s)
    (v : TorusVertex n n) (t s : IncidentEdge (torusGraph n n) v → Fin q) :
    (∑ a, siteWeight (torusGraph n n) p v t a) ≤
      b ^ 4 * ∑ a, siteWeight (torusGraph n n) p v s a := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  calc
    _ ≤ ∏ e, b * p a (s e) :=
      Finset.prod_le_prod₀ (fun e _ ↦ (hp _ _).le) (fun e _ ↦ hb _ _ _)
    _ = _ := by simp [Finset.prod_mul_distrib, incident_card_four, siteWeight]

private theorem critical_site_ratio (v : TorusVertex n n)
    (t s : IncidentEdge (torusGraph n n) v → Fin 2) :
    (∑ a, siteWeight (torusGraph n n) (isingFactor criticalR) v t a) ≤
      625 * ∑ a, siteWeight (torusGraph n n) (isingFactor criticalR) v s a := by
  have hr : criticalR < 2 / 3 := by
    rw [criticalR, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2 / 3)]
    have h : √(2 : ℝ) < 13 / 9 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hz : 0 ≤ criticalR := Real.sqrt_nonneg _
  have he (i j : Fin 2) :
      1 / 3 < isingFactor criticalR i j ∧ isingFactor criticalR i j < 5 / 3 := by
    have ha (a : Fin 2) : isingSpin a = 2 * (a.val : ℝ) - 1 := rfl
    fin_cases i <;> fin_cases j <;> norm_num [isingFactor, ha] <;> constructor <;> linarith
  rw [show (625 : ℝ) = 5 ^ 4 by norm_num]
  exact siteWeight_sum_le (fun i j ↦ (by norm_num : (0 : ℝ) < 1 / 3).trans (he i j).1)
    (fun i j k ↦ by linarith [(he i j).2, (he i k).1]) v t s

omit [Fact (2 < n)] in
private theorem inverse_square_of_moments {δ C κ ρ M Z X Y W : ℝ} {m : ℕ}
    (hδ : 0 ≤ δ) (hC : 0 < C) (hκ : 0 < κ) (hρ : 0 < ρ) (hZ : 0 < Z)
    (hm : ρ * n ≤ m) (hx : X ≤ M * Z) (hy : Y ≤ M * Z) (hx0 : 0 ≤ X) (hy0 : 0 ≤ Y)
    (hw : κ * Z ≤ W) (h1 : δ / C ≤ 1)
    (hg : δ / C * ((m : ℝ) * W) ^ 2 ≤ (81 + δ / C) * Y * X) :
    δ ≤ 82 * C * M ^ 2 / ((ρ * κ) ^ 2 * (n : ℝ) ^ 2) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hmz := hx0.trans hx
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hZ)
  calc
    _ = C * (δ / C * (ρ * n * (κ * Z)) ^ 2) := by field_simp
    _ ≤ C * (δ / C * ((m : ℝ) * W) ^ 2) := by gcongr
    _ ≤ C * ((81 + δ / C) * Y * X) := mul_le_mul_of_nonneg_left hg hC.le
    _ ≤ C * ((81 + 1) * (M * Z) * (M * Z)) := by gcongr
    _ = _ := by ring


variable {ι : Type*} [Fintype ι] {S : ι → Finset (TorusVertex n n)}
  (Φ : Interaction (fun _ : TorusVertex n n ↦ Fin 16) S)
  {k m : ℕ} {J E δ ρ κ M : ℝ}

/-- **Inverse-square gap obstruction.** For two blocks with positive macroscopic
separation and order-one cross moment, upper bounds on their second moments
force an `O(n⁻²)` gap for every exact parent of bounded term size and extensive
total strength. The ground state is the full-rank `D = 2` critical Ising PEPS.
The three classical inequalities use unnormalized finite sums. -/
theorem criticalIsing_gap_le_inverse_square (A B : Finset (TorusVertex n n))
    (hρ : 0 < ρ) (hm : ρ * n ≤ m) (hd : IsGraphSeparated (torusGraph n n) A B (18 * m))
    (hκ : 0 < κ)
    (hcross : κ * (∑ s, isingWeight (torusGraph n n) (√2 - 1) s) ≤
      ∑ s, isingWeight (torusGraph n n) (√2 - 1) s * (magnetization A s * magnetization B s))
    (hA : (∑ s, isingWeight (torusGraph n n) (√2 - 1) s * magnetization A s ^ 2) ≤
      M * ∑ s, isingWeight (torusGraph n n) (√2 - 1) s)
    (hB : (∑ s, isingWeight (torusGraph n n) (√2 - 1) s * magnetization B s ^ 2) ≤
      M * ∑ s, isingWeight (torusGraph n n) (√2 - 1) s)
    (hk : ∀ i, (S i).card ≤ k) (hk0 : 0 < k)
    (hJ : 0 < J) (htot : (∑ i, ‖Φ.term i‖) ≤ J * (n : ℝ) ^ 2)
    (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hline : groundSpace Φ.hamiltonian E =
      Submodule.span ℂ {WithLp.toLp 2 (stateCoeff (criticalIsing n))}) :
    δ ≤ 82 * (comparisonCost 2 k 625 * k ^ 2 * J) * M ^ 2 / ((ρ * κ) ^ 2 * (n : ℝ) ^ 2) := by
  let G := torusGraph n n
  let w := siteWeight G (isingFactor criticalR)
  let L := torusLetters n 2
  let C := comparisonCost 2 k 625 * k ^ 2 * J
  have hC : 0 < C := mul_pos (mul_pos (comparisonCost_pos hk0 (by norm_num))
    (by positivity)) hJ
  have hw : ∀ v t a, 0 < w v t a := critical_siteWeight_pos G
  have hG (v) : ∃ z, G.Adj v z := ⟨_, torusGraph_adj_right v.1 v.2⟩
  have hD (v) : G.degree v ≤ 4 := by
    rw [← card_incidentEdge, incident_card_four]
  have hcan : IsGapped (canonicalParent (tensor L w)) 0 (δ / C) :=
    canonicalParent_isGapped_of_total L _ hw (by norm_num : (1 : ℝ) ≤ 625)
      critical_site_ratio le_rfl Φ hk hk0 hJ htot hH hgap hline
  let e := Edge.ofAdj (torusGraph_adj_right (0 : ZMod n) (0 : ZMod n))
  have h1 := heatBathGap_le_one L hw le_rfl e
    ((canonicalParent_isGapped_iff L hw hG le_rfl e).mp hcan)
  have hi (s) : hiddenWeight w s = isingWeight G (√2 - 1) s :=
    (hiddenWeight_ising G criticalR s).trans (by rw [criticalR_sq])
  have hc : (∑ s, hiddenWeight w s * magnetization B s) = 0 := by
    simp only [hi]
    exact ising_odd G _ B (fun x ↦ x / (n : ℝ) ^ (15 / 8 : ℝ)) fun x ↦ neg_div _ _
  have hb := canonicalParent_gap_mul_cross_sq_le L hw hG hD (div_nonneg hδ hC.le) hcan
    (m := m) hd (magnetization_dependsOn A) (magnetization_dependsOn B) hc
  have hp (s) : 0 < isingWeight G (√2 - 1) s := by
    rw [← hi]
    exact Finset.sum_pos (fun t _ ↦ Finset.prod_pos (fun v _ ↦ hw v _ _)) Finset.univ_nonempty
  refine inverse_square_of_moments hδ hC hκ hρ (Finset.sum_pos
    (fun s _ ↦ hp s) Finset.univ_nonempty) hm hA hB ?_ ?_ hcross h1 ?_
  · exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hp s).le (sq_nonneg _)
  · exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hp s).le (sq_nonneg _)
  · simpa only [hi,
      show ((↑(2 * 4 : ℕ) : ℝ) + 1) ^ 2 = 81 by norm_num] using hb

end TNLean.PEPS.HiddenSpin
