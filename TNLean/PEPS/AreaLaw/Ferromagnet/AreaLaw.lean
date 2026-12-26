/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.GroundState
public import TNLean.PEPS.AreaLaw.Ferromagnet.Boundary

/-!
# An edge area law for globally gapped transverse ferromagnets

The constant is uniform over the graph, local dimensions, interaction and
cut once the gap, locality bounds, growth bounds and number of thresholds
per site have been fixed. The two ordered product bases describe the cut.
Membership of the threshold projections in the singleton algebras expresses
their physical support. No correlation estimate is a hypothesis.

See `docs/new-results/ferromagnetic-mtp2-area-law.md`, Theorem 1.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.L2Operator
open Matrix ProbabilityTheory Real Finset

namespace ManyBody.Ferromagnet

private theorem sqrt_decay {x C c : ℝ} (hC : 0 < C) (d : ℕ)
    (hx : x ≤ C * 2 * exp (-(c * d))) :
    √x ≤ √(C * 2) * exp (-(c / 2 * d)) := by
  apply (sqrt_le_sqrt hx).trans
  rw [Real.sqrt_mul (by positivity : 0 ≤ C * 2)]
  have he : exp (-(c * d)) = exp (-(c / 2 * d)) ^ 2 := by
    rw [sq, ← exp_add]
    congr 1
    ring
  rw [he, Real.sqrt_sq (exp_pos _).le]

/-- **Uniform transverse ferromagnet area law in bits.** The sets of binary
observations separate the two configuration spaces. Each observation is
supported on its assigned site and each site has at most `q` observations.
For ordinary spin systems use the nontrivial thresholds on each chain.
The only spectral assumption is a unique ground state with full-system gap
at least `δ`. -/
theorem uniform_area_law_of_observations {δ : ℝ} (hδ : 0 < δ) (R vR q kg : ℕ) (b₀ Kg : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {V Ω α β : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
      [DistribLattice Ω] [Fintype α] [DecidableEq α]
      [DistribLattice α] [Fintype β] [DecidableEq β] [DistribLattice β]
      {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix Ω Ω ℂ)}
      [IsObservableNet 𝓡 𝓕] {L : Type} [Fintype L] {D : L → Finset V}
      {G : SimpleGraph V} {Φ : LocalInteraction 𝓡 D},
      G.Connected → IsUniformlyLocal G Φ R vR b₀ Kg kg →
      (∀ l, (Φ.term l).IsHermitian) → IsTransverseFerromagnet Φ.hamiltonian →
      ∀ {E : ℝ} {ψ : EuclideanSpace ℂ Ω}, ‖ψ‖ = 1 →
      IsGapped Φ.hamiltonian E δ → groundSpace Φ.hamiltonian E = Submodule.span ℂ {ψ} →
      ∀ (A : Finset V) (e : Ω ≃o α × β) {ι κ : Type} [Fintype ι] [Fintype κ]
        (S : ι → LatticeHom α Bool) (T : κ → LatticeHom β Bool) (a : ι → V) (b : κ → V),
      (∀ i, a i ∈ A) → (∀ j, b j ∉ A) →
      (∀ x, (univ.filter fun i ↦ a i = x).card ≤ q) →
      (∀ x, (univ.filter fun j ↦ b j = x).card ≤ q) →
      (∀ x y, (∀ i, S i x = S i y) → x = y) →
      (∀ x y, (∀ j, T j x = T j y) → x = y) →
      (∀ i, bitProjection (fun z : Ω ↦ S i (e z).1) ∈ 𝓡 {a i}) →
      (∀ j, bitProjection (fun z : Ω ↦ T j (e z).2) ∈ 𝓕 {b j}) →
      let v := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.toEquiv ψ
      vonNeumannEntropy (partialTraceRight (vecMulVec v.ofLp (star v.ofLp)))
        (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian / log 2 ≤
        K * (edgeBoundary G A).card := by
  obtain ⟨C, c, hC, hc, hcl⟩ := exists_norm_ground_correlation_le.{0, 0, 0} hδ R vR b₀
  let W := (q * (Kg * shellSumConst (c / 2 / 3) kg)) ^ 2
  refine ⟨2 * √2 * √(C * 2) * W / log 2, by unfold W; positivity, ?_⟩
  intro V Ω α β _ _ _ _ _ _ _ _ _ _ _ 𝓡 𝓕 _ L _ D G Φ hG hΦ hh hf E ψ hψ hg hl
    A e ι κ _ _ S T a b ha hb hqa hqb hS hT hs ht
  have hH := LocalInteraction.isHermitian_hamiltonian hh
  let v := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.toEquiv ψ
  have hv : ‖v‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans hψ
  have hf' := hf.submatrix e.symm
  have hH' := hH.submatrix e.symm
  have hg' := (isGapped_submatrix_iff e.symm.toEquiv).mpr hg
  have hl' := groundSpace_submatrix_eq_span e.symm.toEquiv hl
  have hP := hf'.born_mtp2 hH' hg' hδ.le hv hl'
  have hpair (i : ι) (j : κ) : √(crossCov (born v) (S i) (T j)) ≤
      √(C * 2) * exp (-(c / 2 * G.dist (a i) (b j))) := by
    apply sqrt_decay hC
    have hd : ∀ x ∈ ({a i} : Finset V), ∀ y ∈ ({b j} : Finset V),
        (G.dist (a i) (b j) : ℕ∞) ≤ G.edist x y := by
      simpa using
        (SimpleGraph.natCast_dist_le_edist (G := G) (u := a i) (v := b j))
    have H := hcl hΦ hh hψ hg hl hd (hs i) (ht j)
    have hm : (crossCov (born v) (S i) (T j) : ℂ) =
        let U := bitProjection (fun z : Ω ↦ S i (e z).1)
        let V := bitProjection (fun z : Ω ↦ T j (e z).2)
        ⟪ψ, toEuclideanCLM (𝕜 := ℂ) (U * V) ψ⟫_ℂ -
          ⟪ψ, toEuclideanCLM (𝕜 := ℂ) U ψ⟫_ℂ * ⟪ψ, toEuclideanCLM (𝕜 := ℂ) V ψ⟫_ℂ :=
      crossCov_eq ψ e.toEquiv (S i) (T j)
    rw [← hm, Complex.norm_real, Real.norm_of_nonneg
      (hP.crossCov_nonneg (born_sum hv) (S i) (T j)), card_singleton,
      Nat.cast_one, one_add_one_eq_two] at H
    exact H.trans (mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_bitProjection_le _)).trans
        (norm_bitProjection_le _)))
  have he := hf'.entropy_le hH' hg' hδ.le hv hl' S T univ univ
    (fun x y h ↦ hS x y fun i ↦ h i (mem_univ i))
    (fun x y h ↦ hT x y fun j ↦ h j (mem_univ j))
  have hsum : ∑ i, ∑ j, √(crossCov (born v) (S i) (T j)) ≤
      √(C * 2) * ((edgeBoundary G A).card * W) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_exp_cross_le hG A a b ha hb q hqa hqb Kg kg hΦ.card_sphere_le
        (by positivity : 0 < c / 2)) (sqrt_nonneg (C * 2)))
    simp only [Finset.mul_sum]
    exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hpair i j
  refine (div_le_div_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_left hsum (by positivity))) (log_nonneg (by norm_num))).trans ?_
  exact le_of_eq (by ring)

end ManyBody.Ferromagnet
