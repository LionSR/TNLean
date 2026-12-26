/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import Mathlib.Analysis.Calculus.Deriv.Basic
import QICLean.Analysis.TraceInequality.TraceMulBound
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Expectation values under on-site deformations of a state with local topological order

Let \(\psi\) be a ground state of a frustration-free Hamiltonian with local topological quantum
order, and let \(\psi(\epsilon)=\bigotimes_vR_v(\epsilon)\psi\) with \(R_v(0)=1\). For a PEPS this
is the perturbation \(A^i\to\sum_j\Lambda(\epsilon)_{ij}A^j\) of the tensors. The derivative at
\(\epsilon=0\) of the expectation value of a local observable is a sum of connected correlations.
These decay by local topological order, so the derivative is bounded by a constant that does not
depend on the number of sites if the errors \(\Delta(l)\) of local topological order are summable
over the sites.

**Scope restriction (derivative at zero):** arXiv:2011.12127, line 2243, says that the derivative
changes smoothly around \(\epsilon=0\). The work cited there, arXiv:1306.4003, proves that the
derivatives at \(\epsilon=0\) stay finite as the system grows. The theorem here is this statement
for the first derivative; see `docs/paper-gaps/cpgsv21_local_order_response_scope.tex`.

## Main results

* `ManyBody.Interaction.norm_expectation_mul_sub_le` — decay of correlations.
* `ManyBody.Interaction.exists_hasDerivAt_expectation_of_hasLocalTQO` — the bound on the derivative.

## References

* [arXiv:2011.12127](https://arxiv.org/abs/2011.12127), Section IV.C, line 2243
* [arXiv:1306.4003](https://arxiv.org/abs/1306.4003), Section "Robustness against perturbations"
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V}

namespace Interaction

variable {Φ : Interaction X T} {ψ : Config X → ℂ}

omit [∀ v, DecidableEq (X v)] in
private lemma sum_norm_sq_eq_one (hψ : star ψ ⬝ᵥ ψ = 1) : ∑ x, ‖ψ x‖ ^ 2 = 1 := by
  have h : ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← hψ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  exact_mod_cast h

private lemma norm_form_le (hψ : star ψ ⬝ᵥ ψ = 1) (A : Matrix (Config X) (Config X) ℂ) :
    ‖star ψ ⬝ᵥ A *ᵥ ψ‖ ≤ ‖A‖ :=
  (norm_star_dotProduct_mulVec_le A ψ).trans_eq (by rw [sum_norm_sq_eq_one hψ, mul_one])

/-- **Decay of correlations from local topological order.** Let \(\psi\) be a unit vector that all
terms annihilate, \(O\) an operator on the ball of radius \(r\) about \(u\) and \(Z\) an operator
supported outside the ball of radius \(r+l\). Then
\(|\langle OZ\rangle-\langle O\rangle\langle Z\rangle|\le2\,\Delta(l)\,\|O\|\,\|Z\|\).
Source: arXiv:1306.4003, Section "Correlation functions". -/
theorem norm_expectation_mul_sub_le (hΦ : ∀ i, (Φ.term i).PosSemidef) {G : SimpleGraph V}
    {Δ : ℕ → ℝ} {M : ℕ} (hTQO : Φ.HasLocalTQO G Δ M) (hψ : star ψ ⬝ᵥ ψ = 1)
    (h0 : ∀ i, Φ.term i *ᵥ ψ = 0) {u : V} {r l : ℕ} (hr : r ≤ M) (hl : 1 ≤ l) (hlM : l ≤ M)
    {O Z : Matrix (Config X) (Config X) ℂ} (hO : O ∈ supportedOperators X (graphBall G u r))
    {D : Finset V} (hZ : Z ∈ supportedOperators X D) (hD : Disjoint (graphBall G u (r + l)) D) :
    ‖star ψ ⬝ᵥ (O * Z) *ᵥ ψ - (star ψ ⬝ᵥ O *ᵥ ψ) * (star ψ ⬝ᵥ Z *ᵥ ψ)‖ ≤
      2 * Δ l * ‖O‖ * ‖Z‖ := by
  have hE := hTQO u r l hr hl hlM O hO
  set P := Φ.regionGroundProjection (graphBall G u (r + l))
  set c := (P * O).trace / P.trace
  set E := P * O * P - c • P with hEdef
  have hP : P *ᵥ ψ = ψ := (regionGroundProjection_mulVec_eq_self_iff hΦ).mpr fun i _ ↦ h0 i
  have hP' : star ψ ᵥ* P = star ψ := by
    have h := congrArg star hP
    rwa [star_mulVec, ← star_eq_conjTranspose,
      (Φ.isStarProjection_regionGroundProjection _).isSelfAdjoint.star_eq] at h
  have hPZ : P * Z = Z * P := commute_of_mem_supportedOperators_of_disjoint
    (Φ.regionGroundProjection_mem_supportedOperators _) hZ hD
  have hcomp (A : Matrix (Config X) (Config X) ℂ) :
      star ψ ⬝ᵥ (P * A * P) *ᵥ ψ = star ψ ⬝ᵥ A *ᵥ ψ := by
    rw [← mulVec_mulVec, hP, ← mulVec_mulVec, dotProduct_mulVec, hP']
  have hPOP : P * O * P = c • P + E := by rw [hEdef]; abel
  have h1 : star ψ ⬝ᵥ O *ᵥ ψ = c + star ψ ⬝ᵥ E *ᵥ ψ := by
    rw [← hcomp O, hPOP, add_mulVec, dotProduct_add, smul_mulVec, hP, dotProduct_smul, hψ,
      smul_eq_mul, mul_one]
  have h2 : star ψ ⬝ᵥ (O * Z) *ᵥ ψ = c * (star ψ ⬝ᵥ Z *ᵥ ψ) + star ψ ⬝ᵥ (E * Z) *ᵥ ψ := by
    have h : P * (O * Z) * P = c • (P * Z) + E * Z := by
      rw [← smul_mul_assoc, ← add_mul, ← hPOP, mul_assoc, mul_assoc, ← hPZ]
      simp only [mul_assoc]
    rw [← hcomp (O * Z), h, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      ← mulVec_mulVec, dotProduct_mulVec _ P, hP', smul_eq_mul]
  have hEn : ‖star ψ ⬝ᵥ E *ᵥ ψ‖ ≤ ‖O‖ * Δ l := (norm_form_le hψ E).trans hE
  rw [h1, h2]
  calc _ = ‖star ψ ⬝ᵥ (E * Z) *ᵥ ψ - (star ψ ⬝ᵥ E *ᵥ ψ) * (star ψ ⬝ᵥ Z *ᵥ ψ)‖ := by ring_nf
    _ ≤ ‖O‖ * Δ l * ‖Z‖ + ‖O‖ * Δ l * ‖Z‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_form_le hψ _).trans ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hE (norm_nonneg _)))
      · rw [norm_mul]
        exact mul_le_mul hEn (norm_form_le hψ Z) (norm_nonneg _) ((norm_nonneg _).trans hEn)
    _ = _ := by ring

/-- The derivative at zero of a product deformation of a vector. -/
private lemma hasDerivAt_piKronecker_mulVec {R : (v : V) → ℝ → Matrix (X v) (X v) ℂ}
    {Z : (v : V) → Matrix (X v) (X v) ℂ} (hR : ∀ v, R v 0 = 1)
    (hZ : ∀ v a b, HasDerivAt (fun ε ↦ R v ε a b) (Z v a b) 0) :
    HasDerivAt (fun ε ↦ piKronecker (fun v ↦ R v ε) *ᵥ ψ) (∑ v, placeAt v (Z v) *ᵥ ψ) 0 := by
  refine hasDerivAt_pi.mpr fun x ↦ ?_
  have h : HasDerivAt (fun ε ↦ ∑ y, (∏ v, R v ε (x v) (y v)) * ψ y)
      (∑ y, (∑ v, (∏ w ∈ Finset.univ.erase v, R w 0 (x w) (y w)) • Z v (x v) (y v)) * ψ y) 0 :=
    HasDerivAt.fun_sum fun y _ ↦
      (HasDerivAt.fun_finsetProd fun v _ ↦ hZ v (x v) (y v)).mul_const _
  refine h.congr_deriv ?_
  simp only [Finset.sum_apply, placeAt_mulVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  refine (Fintype.sum_of_injective (Function.update x v) (Function.update_injective x v) _ _
    ?_ ?_).symm
  · intro y hy
    obtain ⟨w, hw, hne⟩ : ∃ w, w ≠ v ∧ x w ≠ y w := by
      by_contra! hc
      refine hy ⟨y v, funext fun w ↦ ?_⟩
      by_cases hw : w = v
      · subst hw; simp
      · rw [Function.update_of_ne hw, hc w hw]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
      (by rw [hR, one_apply_ne hne]), zero_smul, zero_mul]
  · intro b
    rw [Finset.prod_eq_one fun w hw ↦ by
      rw [hR, Function.update_of_ne (Finset.ne_of_mem_erase hw), one_apply_eq], one_smul,
      Function.update_self]

/-- **The response of a local observable is bounded uniformly in the system size.** Let \(\psi\)
be a unit vector that is annihilated by all terms of a Hamiltonian with local topological quantum
order up to the scale \(M\), and let \(\psi(\epsilon)=\bigotimes_vR_v(\epsilon)\psi\) with
\(R_v(0)=1\), \(R_v'(0)=Z_v\) and \(\|Z_v\|\le g\). For an operator \(O\) on the ball of radius
\(r\) about \(u\) the expectation value in \(\psi(\epsilon)\) has a derivative at \(0\), and its
norm is at most \(4g\|O\|\sum_v\delta_v\). Here \(\delta_v=\Delta(m_v)\) if \(v\) is outside the
ball of radius \(r+m_v\) with \(1\le m_v\le M\), and \(\delta_v=1\) for the remaining sites, where
\(m_v=0\). The sum does not grow with the system if \(M\) grows with it and \(\Delta\) decays fast
enough. Source: arXiv:2011.12127, line 2243, and arXiv:1306.4003, Section "Robustness against
perturbations". -/
theorem exists_hasDerivAt_expectation_of_hasLocalTQO (hΦ : ∀ i, (Φ.term i).PosSemidef)
    {G : SimpleGraph V} {Δ : ℕ → ℝ} {M : ℕ} (hTQO : Φ.HasLocalTQO G Δ M)
    (hψ : star ψ ⬝ᵥ ψ = 1) (h0 : ∀ i, Φ.term i *ᵥ ψ = 0)
    {R : (v : V) → ℝ → Matrix (X v) (X v) ℂ} {Z : (v : V) → Matrix (X v) (X v) ℂ}
    (hR : ∀ v, R v 0 = 1) (hZ : ∀ v a b, HasDerivAt (fun ε ↦ R v ε a b) (Z v a b) 0)
    {g : ℝ} (hg : ∀ v, ‖Z v‖ ≤ g) {u : V} {r : ℕ} (hr : r ≤ M)
    {O : Matrix (Config X) (Config X) ℂ} (hO : O ∈ supportedOperators X (graphBall G u r))
    {m : V → ℕ} (hm : ∀ v, m v ≤ M) (hmG : ∀ v, m v ≠ 0 → v ∉ graphBall G u (r + m v)) :
    let φ (ε : ℝ) : Config X → ℂ := piKronecker (fun v ↦ R v ε) *ᵥ ψ
    ∃ e : ℂ, HasDerivAt (fun ε ↦ (star (φ ε) ⬝ᵥ O *ᵥ φ ε) / (star (φ ε) ⬝ᵥ φ ε)) e 0 ∧
      ‖e‖ ≤ 4 * g * ‖O‖ * ∑ v, if m v = 0 then 1 else Δ (m v) := by
  intro φ
  let z (v : V) : Matrix (Config X) (Config X) ℂ := placeAt v (Z v)
  let c (A : Matrix (Config X) (Config X) ℂ) (v : V) : ℂ :=
    star ψ ⬝ᵥ (A * z v) *ᵥ ψ - (star ψ ⬝ᵥ A *ᵥ ψ) * (star ψ ⬝ᵥ z v *ᵥ ψ)
  have hK := hasDerivAt_piKronecker_mulVec (ψ := ψ) hR hZ
  have hK0 : piKronecker (fun v ↦ R v 0) *ᵥ ψ = ψ := by simp [hR]
  have hform (A : Matrix (Config X) (Config X) ℂ) :
      HasDerivAt (fun ε ↦ star (piKronecker (fun v ↦ R v ε) *ᵥ ψ) ⬝ᵥ
        A *ᵥ (piKronecker (fun v ↦ R v ε) *ᵥ ψ))
        (∑ v, (star (star ψ ⬝ᵥ (Aᴴ * z v) *ᵥ ψ) + star ψ ⬝ᵥ (A * z v) *ᵥ ψ)) 0 := by
    have hterm (v : V) : star (z v *ᵥ ψ) ⬝ᵥ A *ᵥ ψ = star (star ψ ⬝ᵥ (Aᴴ * z v) *ᵥ ψ) := by
      rw [← star_dotProduct, ← mulVec_mulVec, star_mulVec Aᴴ, conjTranspose_conjTranspose,
        dotProduct_mulVec]
    have h : HasDerivAt (fun ε ↦ star (piKronecker (fun v ↦ R v ε) *ᵥ ψ) ⬝ᵥ
        A *ᵥ (piKronecker (fun v ↦ R v ε) *ᵥ ψ))
        (star (∑ v, z v *ᵥ ψ) ⬝ᵥ A *ᵥ ψ + star ψ ⬝ᵥ A *ᵥ ∑ v, z v *ᵥ ψ) 0 := by
      have hx := hasDerivAt_pi.mp hK
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ ((hx x).star).mul
        (HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ (hx y).const_mul (A x y))).congr_deriv ?_
      simp only [hK0]
      rw [Finset.sum_add_distrib]
      rfl
    refine h.congr_deriv ?_
    simp only [star_sum, sum_dotProduct, mulVec_sum, dotProduct_sum, hterm, mulVec_mulVec,
      Finset.sum_add_distrib]
  have hc (A : Matrix (Config X) (Config X) ℂ) (hA : A ∈ supportedOperators X (graphBall G u r))
      (v : V) : ‖c A v‖ ≤ 2 * g * ‖A‖ * if m v = 0 then 1 else Δ (m v) := by
    have hz : ‖z v‖ ≤ g := (norm_placeAt_le v (Z v)).trans (hg v)
    have hg0 : 0 ≤ g := (norm_nonneg _).trans hz
    split_ifs with hv
    · calc ‖c A v‖ ≤ ‖A‖ * g + ‖A‖ * g := (norm_sub_le _ _).trans <| by
            rw [norm_mul]
            exact add_le_add ((norm_form_le hψ _).trans ((norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_left hz (norm_nonneg _))))
              (mul_le_mul (norm_form_le hψ A) ((norm_form_le hψ _).trans hz) (norm_nonneg _)
                (norm_nonneg _))
        _ = _ := by ring
    · have h1 := norm_expectation_mul_sub_le hΦ hTQO hψ h0 hr (Nat.one_le_iff_ne_zero.mpr hv)
        (hm v) hA (placeAt_mem_supportedOperators v (Z v))
        (Finset.disjoint_singleton_right.mpr (hmG v hv))
      have hΔ : 0 ≤ Δ (m v) * ‖A‖ := by
        rw [mul_comm]
        exact (norm_nonneg _).trans (hTQO u r (m v) hr (Nat.one_le_iff_ne_zero.mpr hv) (hm v) A hA)
      calc _ ≤ 2 * Δ (m v) * ‖A‖ * ‖z v‖ := h1
        _ ≤ 2 * Δ (m v) * ‖A‖ * g := mul_le_mul_of_nonneg_left hz (by linarith)
        _ = _ := by ring
  refine ⟨∑ v, (star (c Oᴴ v) + c O v), ?_, ?_⟩
  · have h1 := hform 1
    simp only [one_mulVec] at h1
    refine ((hform O).div h1 ?_).congr_deriv ?_
    · simp [hK0, hψ]
    · simp only [hK0, hψ, mul_one, one_pow, div_one, conjTranspose_one, one_mul]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have h2 : star (star ψ ⬝ᵥ Oᴴ *ᵥ ψ) = star ψ ⬝ᵥ O *ᵥ ψ := by
        rw [← star_dotProduct, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
      simp only [c, star_sub, star_mul', h2]
      ring
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have h1 := hc Oᴴ (star_mem hO) v
    rw [l2_opNorm_conjTranspose] at h1
    refine (norm_add_le _ _).trans ?_
    rw [norm_star]
    linarith [hc O hO v]

end Interaction

end ManyBody
