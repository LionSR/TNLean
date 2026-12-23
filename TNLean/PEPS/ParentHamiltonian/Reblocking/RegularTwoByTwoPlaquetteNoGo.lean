/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularTwoByTwoInhomogeneousUnitary

/-!
# Canonical plaquette-projector no-go theorems for `2 × 2` regular PEPS renormalization

For the trivial product regular `G`-isometric tensor (`G := Unit`, `P := Fin d`, `|0⟩` at every
site), the canonical `2 × 2` labelled plaquette-projector Hamiltonian `H_plaq = ∑_q (1 - Π_q)`
is diagonal in the computational basis with energy counting excited plaquettes. We prove two sharp
no-go theorems showing that literal operator equality
`M H_f M† = H_c ⊗ 1 + 1 ⊗ H_anc` fails for SCP10 §5's canonical plaquette-projector parents
(with no prior Hermiticity, positivity, or locality assumption on `H_anc`):

1. **Arbitrary-unitary no-go (`w = h = 2`, all `d ≥ 3`):** no unitary matrix `M` of any circuit
   depth and no ancilla operator `H_anc` satisfies `M H_f M† = H_c ⊗ 1 + 1 ⊗ H_anc`, because
   `dim ker(H_c - 4I) = d^4 - 1 > 16(d - 1) = dim ker(H_f - 4I)`.
2. **Universal depth-1 no-go (all `w, h ≥ 2`, all `d ≥ 2`):** no site-dependent depth-1
   blockwise unitary `Uloc` and no `H_anc` satisfies `M H_f M† = H_c ⊗ 1 + 1 ⊗ H_anc`.

Source: SCP10, arXiv:1001.3807, Section 5 and Observation 6.6
(`Papers/1001.3807/paper_v3.tex`, lines 1440–1525, 1888–1915); see
`docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex` and
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`.
-/

noncomputable section
open scoped BigOperators Matrix InnerProductSpace ComplexOrder
namespace TNLean.PEPS

/-! ### Shared trivial product-state witness (`G := Unit`, `P := Fin d`) -/

section TrivialProductWitness

/-- Trivial product regular `Unit`-isometric tensor placing `|0⟩ ∈ ℂ^d` at every site. -/
def trivialProductTensor (d : ℕ) [NeZero d] : (Fin 4 → Unit) → Fin d → ℂ :=
  fun _ s ↦ if s = 0 then 1 else 0

/-- `trivialProductTensor d` is regular `Unit`-isometric (`c = 1`). -/
theorem isGIsometric_trivialProductTensor (d : ℕ) [NeZero d] :
    IsGIsometric (regularLegRepresentation (G := Unit) (Fin 4))
      (regularSiteMap (trivialProductTensor d)) where
  invariant g := by rw [Subsingleton.elim g 1, map_one]; rfl
  injOn_invariants x _ hx := by
    funext η; have h0 := congrFun hx 0
    change ∑ θ : Fin 4 → Unit, trivialProductTensor d θ 0 * x θ = 0 at h0
    simp only [trivialProductTensor, ↓reduceIte, one_mul, Finset.univ_unique,
      Finset.sum_singleton] at h0
    simpa [Subsingleton.elim η default] using h0
  exists_inner_eq := by
    refine ⟨1, one_pos, fun x _ y _ ↦ ?_⟩
    have hT (z : (Fin 4 → Unit) → ℂ) (s : Fin d) :
        regularSiteMap (trivialProductTensor d) z s = if s = 0 then z default else 0 := by
      change ∑ θ : Fin 4 → Unit, trivialProductTensor d θ s * z θ = _
      simp [trivialProductTensor, Finset.univ_unique]
    simp only [Complex.ofReal_one, one_mul, dotProduct, Pi.star_apply, hT, apply_ite star,
      star_zero, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.univ_unique, Finset.sum_singleton]

/-- Number of `2 × 2` labelled plaquettes containing at least one nonzero spin of `σ`. -/
def plaquetteEnergy (w h : ℕ) [NeZero w] [NeZero h] {d : ℕ} [NeZero d]
    (σ : TorusVertex w h → Fin d) : ℕ :=
  (Finset.univ.filter fun q : TorusVertex w h ↦
    ∃ v ∈ torusLabelledPlaquetteRegion q, σ v ≠ 0).card

/-- For `trivialProductTensor d`, the canonical labelled plaquette projector is
`1 - |0000⟩⟨0000|`. Source: SCP10, Section 5. -/
theorem torusLabelledPlaquetteProjector_trivialProduct {w h d : ℕ} [NeZero w] [NeZero h]
    [Fact (1 < w)] [Fact (1 < h)] [NeZero d] (q : TorusVertex w h) :
    torusLabelledPlaquetteProjector (width := w) (height := h)
      (fun t r d' l ↦ trivialProductTensor d ![t, r, d', l]) q =
      Matrix.diagonal (fun σ : RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q) ↦
        if σ = 0 then (0 : ℂ) else 1) := by
  classical
  let aC : Unit → Unit → Unit → Unit → Fin d → ℂ :=
    fun t r d' l ↦ trivialProductTensor d ![t, r, d', l]
  have hopen (θ : Fin 4 × Fin 2 → Unit) :
      torusLabelledPlaquetteOpenWeight (width := w) (height := h) aC q θ =
        Pi.single
          (0 : RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) (1 : ℂ) := by
    funext σ
    simp only [torusLabelledPlaquetteOpenWeight, aC, trivialProductTensor, Finset.univ_unique,
      Finset.sum_singleton, Fintype.prod_boole, Pi.single_apply]
    have hiff : (∀ i : Fin 4, σ (torusLabelledPlaquetteCorner q i) = 0) ↔ σ = 0 :=
      ⟨fun h ↦ funext fun v ↦ by simpa using h ((torusLabelledPlaquetteCorner q).symm v),
       fun h i ↦ by rw [h]; rfl⟩
    simp [hiff]
  ext τ σ
  have hcol : torusLabelledPlaquetteProjector aC q *ᵥ Pi.single σ (1 : ℂ) =
      Matrix.diagonal (fun s ↦ if s = 0 then (0 : ℂ) else 1) *ᵥ Pi.single σ (1 : ℂ) := by
    by_cases hσ : σ = 0
    · subst hσ
      have hmem : Pi.single (0 : RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
          (1 : ℂ) ∈ torusLabelledPlaquetteGroundSpace aC q :=
        Submodule.subset_span ⟨fun _ ↦ (), hopen _⟩
      rw [← ker_torusLabelledPlaquetteProjector aC q] at hmem
      rw [show torusLabelledPlaquetteProjector aC q *ᵥ Pi.single 0 (1 : ℂ) = 0 from
        LinearMap.mem_ker.mp hmem]
      funext x; rw [Matrix.mulVec_diagonal]; by_cases hx : x = 0 <;> simp [hx]
    · have horth : ∀ v ∈ torusLabelledPlaquetteGroundSpace aC q,
          star v ⬝ᵥ Pi.single σ (1 : ℂ) = 0 := fun v hv ↦
        Submodule.span_induction (fun u hu ↦ by
          rcases hu with ⟨θ, rfl⟩; rw [hopen θ]; simp only [dotProduct, Pi.star_apply,
            Pi.single_apply, RCLike.star_def, MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hσ])
          (by simp only [star_zero, dotProduct_single, Pi.zero_apply,
             mul_one]) (fun _ _ _ _ hx hy ↦ by rw [star_add, add_dotProduct, hx, hy, add_zero])
          (fun _ _ _ hx ↦ by rw [star_smul, smul_dotProduct, hx, smul_zero]) hv
      rw [torusLabelledPlaquetteProjector_mulVec_eq_self_of_orthogonal aC q horth]
      funext x; rw [Matrix.mulVec_diagonal]; by_cases hx : x = σ <;> simp [hx, hσ]
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hcol τ

/-- The canonical labelled plaquette-projector Hamiltonian of `trivialProductTensor d` is diagonal
with eigenvalue `plaquetteEnergy w h σ`. Source: SCP10, Section 5. -/
theorem hamiltonian_trivialProduct_eq_diagonal {w h d : ℕ} [NeZero w] [NeZero h]
    [Fact (1 < w)] [Fact (1 < h)] [NeZero d] :
    (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin d)
      torusLabelledPlaquetteRegion (torusLabelledPlaquetteProjector (width := w) (height := h)
        (fun t r d' l ↦ trivialProductTensor d ![t, r, d', l]))).hamiltonian =
      Matrix.diagonal (fun σ : TorusVertex w h → Fin d ↦ (plaquetteEnergy w h σ : ℂ)) := by
  classical
  have hplace (q : TorusVertex w h) :
      ManyBody.place (X := fun _ : TorusVertex w h ↦ Fin d) (torusLabelledPlaquetteRegion q)
        (Matrix.diagonal (fun s : RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q) ↦
          if s = 0 then (0 : ℂ) else 1)) =
      Matrix.diagonal (fun σ : TorusVertex w h → Fin d ↦
        if ∃ v ∈ torusLabelledPlaquetteRegion q, σ v ≠ 0 then (1 : ℂ) else 0) := by
    ext σ τ; rw [ManyBody.place_apply]
    by_cases hστ : σ = τ
    · subst hστ; simp only [Matrix.diagonal_apply_eq]
      have hiff : (fun v : {v // v ∈ torusLabelledPlaquetteRegion q} ↦ σ v.val) = 0 ↔
          ¬ ∃ v ∈ torusLabelledPlaquetteRegion q, σ v ≠ 0 := by simp only [funext_iff,
            Pi.zero_apply, Subtype.forall, Prod.forall, ne_eq, Prod.exists, not_exists, not_and,
            Decidable.not_not]
      by_cases h : ∃ v ∈ torusLabelledPlaquetteRegion q, σ v ≠ 0 <;> simp [hiff, h]
    · rw [Matrix.diagonal_apply_ne _ hστ]; split_ifs with hout
      · exact Matrix.diagonal_apply_ne _ fun heq ↦ hστ (funext fun v ↦
          if hv : v ∈ torusLabelledPlaquetteRegion q then congrFun heq ⟨v, hv⟩ else hout v hv)
      · rfl
  rw [ManyBody.Interaction.hamiltonian_ofPlace]
  simp_rw [torusLabelledPlaquetteProjector_trivialProduct, hplace]
  ext σ τ; rw [Matrix.sum_apply, Matrix.diagonal_apply]; simp only [Matrix.diagonal_apply]
  by_cases hστ : σ = τ <;> simp only [hστ, ↓reduceIte, ne_eq, Prod.exists, Finset.sum_boole,
    plaquetteEnergy, Finset.sum_const_zero]

end TrivialProductWitness

/-! ### Ancilla positivity and tensor-sum eigenbasis helpers -/

section AncillaPositivity

private theorem tensorSum_diagonal_eigenvector {C Anc : Type*} [Fintype C] [DecidableEq C]
    [Fintype Anc] [DecidableEq Anc] (E : C → ℂ) {Hanc : Matrix Anc Anc ℂ}
    {Ω : EuclideanSpace ℂ Anc} (hHancΩ : Hanc *ᵥ Ω.ofLp = 0) (σ : C) :
    (Matrix.kroneckerMap (· * ·) (Matrix.diagonal E) (1 : Matrix Anc Anc ℂ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc) *ᵥ
      (physicalStateProduct (EuclideanSpace.basisFun C ℂ σ) Ω).ofLp =
      E σ • (physicalStateProduct (EuclideanSpace.basisFun C ℂ σ) Ω).ofLp := by
  rw [Matrix.add_mulVec]; funext ⟨σ', r⟩
  have h1 : (Matrix.kroneckerMap (· * ·) (Matrix.diagonal E) (1 : Matrix Anc Anc ℂ) *ᵥ
      (physicalStateProduct (EuclideanSpace.basisFun C ℂ σ) Ω).ofLp) (σ', r) =
      E σ * (if σ' = σ then 1 else 0) * Ω.ofLp r := by
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.diagonal_apply, Matrix.one_apply, physicalStateProduct, EuclideanSpace.basisFun_apply]
    rw [Finset.sum_eq_single σ (fun a _ ha ↦ by simp only [mul_ite, mul_one, mul_zero, ne_eq, ha,
      not_false_eq_true, PiLp.single_eq_of_ne, zero_mul,
      Finset.sum_const_zero]) (by simp only [Finset.mem_univ,
      not_true_eq_false, mul_ite, mul_one, mul_zero, PiLp.single_eq_same, one_mul, ite_mul,
      zero_mul, Finset.sum_ite_eq, ↓reduceIte, ite_eq_right_iff, mul_eq_zero, IsEmpty.forall_iff]),
      Finset.sum_eq_single r (fun b _ hb ↦ by simp only [Ne.symm hb, ↓reduceIte, mul_zero,
        PiLp.single_eq_same, one_mul, zero_mul]) (by simp only [Finset.mem_univ,
        not_true_eq_false, ↓reduceIte, mul_one, PiLp.single_eq_same, one_mul, ite_mul, zero_mul,
        ite_eq_right_iff, mul_eq_zero, IsEmpty.forall_iff])]
    by_cases hss : σ' = σ <;> simp [hss]
  have h2 : (Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc *ᵥ
      (physicalStateProduct (EuclideanSpace.basisFun C ℂ σ) Ω).ofLp) (σ', r) = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply, physicalStateProduct, EuclideanSpace.basisFun_apply]
    rw [Finset.sum_eq_single σ' (fun a _ ha ↦ by simp only [Ne.symm ha, ↓reduceIte, zero_mul,
      PiLp.single_apply, ite_mul, one_mul, mul_ite, mul_zero, ite_self,
      Finset.sum_const_zero]) (by simp only [Finset.mem_univ,
      not_true_eq_false, ↓reduceIte, one_mul, PiLp.single_apply, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, ite_eq_right_iff, IsEmpty.forall_iff])]
    by_cases hss : σ' = σ
    · subst hss; simpa [Matrix.mulVec, dotProduct] using congrFun hHancΩ r
    · simp [hss]
  rw [Pi.add_apply, h1, h2, add_zero]
  simp [physicalStateProduct, EuclideanSpace.basisFun_apply]

/-- Any unitary `M` conjugating a PSD fine Hamiltonian `H_f` (`H_f |f₀⟩ = 0`) to
`H_c ⊗ 1 + 1 ⊗ H_anc` with `H_c ≥ 0` and unique ground state `|c₀⟩` forces `H_anc ≥ 0`,
`M |f₀⟩ = |c₀⟩ ⊗ Ω`, `‖Ω‖ = 1`, and `H_anc Ω = 0` (with no Hermiticity or PSD assumption
on `H_anc`). -/
theorem exists_ancillaGroundState_of_unitary_conj_tensorSum
    {F C Anc : Type*} [Fintype F] [DecidableEq F] [Fintype C] [DecidableEq C]
    [Fintype Anc] [DecidableEq Anc]
    {M : Matrix (C × Anc) F ℂ} (hM : M.IsUnitaryBetween)
    {Hf : Matrix F F ℂ} (hHf : Hf.PosSemidef)
    {Hc : Matrix C C ℂ} (hHc : Hc.PosSemidef)
    {Hanc : Matrix Anc Anc ℂ} {f₀ : F} {c₀ : C}
    (hf₀ : Hf *ᵥ Pi.single f₀ 1 = 0)
    (hc₀ : Hc *ᵥ Pi.single c₀ 1 = 0)
    (hkerC : ∀ u : C → ℂ, Hc *ᵥ u = 0 → ∀ c ≠ c₀, u c = 0)
    (heq : M * Hf * Mᴴ =
      Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 Hanc) :
    Hanc.PosSemidef ∧ ∃ Ω : EuclideanSpace ℂ Anc, ‖Ω‖ = 1 ∧
      M *ᵥ Pi.single f₀ 1 =
        (physicalStateProduct (EuclideanSpace.basisFun C ℂ c₀) Ω).ofLp ∧
      Hanc *ᵥ Ω.ofLp = 0 := by
  have hL_psd : (M * Hf * Mᴴ).PosSemidef := hHf.mul_mul_conjTranspose_same M
  have hHc1_psd : (Matrix.kroneckerMap (· * ·) Hc (1 : Matrix Anc Anc ℂ)).PosSemidef :=
    hHc.kronecker Matrix.PosSemidef.one
  have h1Hanc_herm : (Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc).IsHermitian := by
    rw [show Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc =
        M * Hf * Mᴴ - Matrix.kroneckerMap (· * ·) Hc 1 by rw [heq, add_sub_cancel_left]]
    exact hL_psd.isHermitian.sub hHc1_psd.isHermitian
  have hHanc_herm : Hanc.IsHermitian := by
    ext r₁ r₂; simpa [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply] using
      congrFun (congrFun h1Hanc_herm.eq (c₀, r₁)) (c₀, r₂)
  have hHanc_psd : Hanc.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHanc_herm fun ξ ↦ ?_
    let v : C × Anc → ℂ := fun p ↦ (if p.1 = c₀ then 1 else 0) * ξ p.2
    have hq := hL_psd.dotProduct_mulVec_nonneg v
    have hHc1_v : Matrix.kroneckerMap (· * ·) Hc (1 : Matrix Anc Anc ℂ) *ᵥ v = 0 := by
      funext ⟨c, r⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, v,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Pi.zero_apply]
      rw [Finset.sum_eq_single c₀ (fun c' _ hc' ↦ by simp only [hc', ↓reduceIte,
        Finset.sum_const_zero]) (by simp only [Finset.mem_univ,
        not_true_eq_false, ↓reduceIte, one_mul, Finset.sum_ite_eq, mul_eq_zero,
        IsEmpty.forall_iff]),
        Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [Ne.symm hr']) (by simp)]
      have hc₀' : Hc c c₀ = 0 := by simpa [Matrix.mulVec_single_one] using congrFun hc₀ c
      simp [hc₀']
    have h1Hanc_v : Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc *ᵥ v =
        fun p : C × Anc ↦ (if p.1 = c₀ then 1 else 0) * (Hanc *ᵥ ξ) p.2 := by
      funext ⟨c, r⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, v,
        Matrix.one_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single c (fun c' _ hc' ↦ by simp [Ne.symm hc']) (by simp)]
      by_cases hc : c = c₀ <;> simp [hc]
    rw [heq, Matrix.add_mulVec, hHc1_v, zero_add, h1Hanc_v] at hq
    have hdot :
        star v ⬝ᵥ (fun p : C × Anc ↦ (if p.1 = c₀ then 1 else 0) * (Hanc *ᵥ ξ) p.2) =
        star ξ ⬝ᵥ (Hanc *ᵥ ξ) := by
      simp only [dotProduct, Pi.star_apply, v, Fintype.sum_prod_type, star_mul', apply_ite star,
        star_one, star_zero]
      rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ by simp [hc]) (by simp)]; simp
    rwa [hdot] at hq
  have h1Hanc_psd : (Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hHanc_psd
  let ψ₀ : C × Anc → ℂ := M *ᵥ Pi.single f₀ 1
  have hsum_zero : Matrix.kroneckerMap (· * ·) Hc (1 : Matrix Anc Anc ℂ) *ᵥ ψ₀ +
      Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc *ᵥ ψ₀ = 0 := by
    rw [← Matrix.add_mulVec, ← heq]; dsimp only [ψ₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (M * Hf), hM.1, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hf₀, Matrix.mulVec_zero]
  have hq_sum :
      star ψ₀ ⬝ᵥ (Matrix.kroneckerMap (· * ·) Hc (1 : Matrix Anc Anc ℂ) *ᵥ ψ₀) +
      star ψ₀ ⬝ᵥ (Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc *ᵥ ψ₀) = 0 := by
    rw [← dotProduct_add, hsum_zero, dotProduct_zero]
  have hAψ₀ : Matrix.kroneckerMap (· * ·) Hc (1 : Matrix Anc Anc ℂ) *ᵥ ψ₀ = 0 :=
    hHc1_psd.dotProduct_mulVec_zero_iff.mp ((add_eq_zero_iff_of_nonneg
      (hHc1_psd.dotProduct_mulVec_nonneg ψ₀)
      (h1Hanc_psd.dotProduct_mulVec_nonneg ψ₀)).mp hq_sum).1
  have hBψ₀ : Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc *ᵥ ψ₀ = 0 := by
    rwa [hAψ₀, zero_add] at hsum_zero
  have hψ₀_vanish (c : C) (hc : c ≠ c₀) (r : Anc) : ψ₀ (c, r) = 0 :=
    hkerC (fun c' ↦ ψ₀ (c', r)) (funext fun c' ↦ by
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Fintype.sum_prod_type,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using
        congrFun hAψ₀ (c', r)) c hc
  let Ω : EuclideanSpace ℂ Anc := WithLp.toLp 2 (fun r ↦ ψ₀ (c₀, r))
  have hψ₀_prod :
      ψ₀ = (physicalStateProduct (EuclideanSpace.basisFun C ℂ c₀) Ω).ofLp := by
    funext ⟨c, r⟩; by_cases hc : c = c₀
    · subst hc; simp [physicalStateProduct, EuclideanSpace.basisFun_apply, Ω]
    · simp [physicalStateProduct, EuclideanSpace.basisFun_apply, hψ₀_vanish c hc r, hc]
  have hnorm_sq : ‖Ω‖ ^ 2 = 1 := by
    have h1 : star ψ₀ ⬝ᵥ ψ₀ = 1 := by
      dsimp only [ψ₀]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM.1,
        Matrix.one_mulVec]; simp only [dotProduct, Pi.star_apply, Pi.single_apply, RCLike.star_def,
          MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
    have h2 : star ψ₀ ⬝ᵥ ψ₀ = star Ω.ofLp ⬝ᵥ Ω.ofLp := by
      rw [hψ₀_prod]; simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type,
        physicalStateProduct, EuclideanSpace.basisFun_apply, star_mul']
      rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ by simp [hc]) (by simp)]; simp
    have h3 : RCLike.re (star Ω.ofLp ⬝ᵥ Ω.ofLp) = 1 := by
      simpa using congrArg Complex.re (h2.symm.trans h1)
    rw [Matrix.re_star_dotProduct_self_eq_norm_sq] at h3; simpa only [sq_eq_one_iff,
      PiLp.continuousLinearEquiv_symm_apply, WithLp.toLp_ofLp] using h3
  refine ⟨hHanc_psd, Ω, by nlinarith only [hnorm_sq, norm_nonneg Ω], hψ₀_prod, funext fun r ↦ ?_⟩
  simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using congrFun hBψ₀ (c₀, r)

end AncillaPositivity

/-! ### Plaquette-energy combinatorics -/

section PlaquetteEnergyCombinatorics

private def plaquettesOf {w h : ℕ} [NeZero w] [NeZero h] (v : TorusVertex w h) :
    Finset (TorusVertex w h) :=
  Finset.univ.filter fun q ↦ v ∈ torusLabelledPlaquetteRegion q

private theorem plaquettesOf_eq {w h : ℕ} [NeZero w] [NeZero h] (v : TorusVertex w h) :
    plaquettesOf v =
      ({v.1, v.1 - 1} : Finset (ZMod w)) ×ˢ ({v.2, v.2 - 1} : Finset (ZMod h)) := by
  ext ⟨qx, qy⟩
  simp only [plaquettesOf, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_torusLabelledPlaquetteRegion_iff, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton]
  have h1 (n : ℕ) (a b : ZMod n) : a = b + 1 ↔ b = a - 1 :=
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  simp [h1, eq_comm]

private theorem zmod_ne_sub_one {n : ℕ} [NeZero n] [Fact (1 < n)] (x : ZMod n) : x ≠ x - 1 := by
  intro h
  have h1 : (1 : ZMod n) = 0 := by linear_combination h
  have h2 := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 n).mp (by simp [h1]))
  have := Fact.out (p := 1 < n); omega

private theorem zmod_natCast_ne_zero {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 := fun h ↦ by
  have := Nat.le_of_dvd hk0 ((ZMod.natCast_eq_zero_iff k n).mp h); omega

private theorem card_plaquettesOf {w h : ℕ} [NeZero w] [NeZero h] [Fact (1 < w)] [Fact (1 < h)]
    (v : TorusVertex w h) : (plaquettesOf v).card = 4 := by
  rw [plaquettesOf_eq, Finset.card_product,
    Finset.card_pair (zmod_ne_sub_one v.1), Finset.card_pair (zmod_ne_sub_one v.2)]

private theorem plaquettesOf_subset_excited {w h d : ℕ} [NeZero w] [NeZero h] [NeZero d]
    {σ : TorusVertex w h → Fin d} {v : TorusVertex w h} (hv : σ v ≠ 0) :
    plaquettesOf v ⊆ Finset.univ.filter (fun q : TorusVertex w h ↦
      ∃ u ∈ torusLabelledPlaquetteRegion q, σ u ≠ 0) :=
  fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ q, v, (Finset.mem_filter.mp hq).2, hv⟩

private theorem plaquetteEnergy_zero {w h d : ℕ} [NeZero w] [NeZero h] [NeZero d] :
    plaquetteEnergy w h (0 : TorusVertex w h → Fin d) = 0 := by simp [plaquetteEnergy]

private theorem plaquetteEnergy_eq_zero_iff {w h d : ℕ} [NeZero w] [NeZero h] [NeZero d]
    (σ : TorusVertex w h → Fin d) : plaquetteEnergy w h σ = 0 ↔ σ = 0 := by
  refine ⟨fun h0 ↦ funext fun v ↦ ?_, fun h0 ↦ h0 ▸ plaquetteEnergy_zero⟩
  by_contra hv
  have hpos : 0 < plaquetteEnergy w h σ := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
    ⟨Finset.mem_univ v, v, by simp only [torusLabelledPlaquetteRegion, Prod.mk.eta,
      Finset.mem_insert, Finset.mem_singleton, true_or], hv⟩⟩
  omega

private theorem plaquetteEnergy_update_single {w h d : ℕ} [NeZero w] [NeZero h]
    [Fact (1 < w)] [Fact (1 < h)] [NeZero d] (v : TorusVertex w h) {s : Fin d} (hs : s ≠ 0) :
    plaquetteEnergy w h (Function.update (0 : TorusVertex w h → Fin d) v s) = 4 := by
  have heq : Finset.univ.filter (fun q : TorusVertex w h ↦
      ∃ u ∈ torusLabelledPlaquetteRegion q,
        Function.update (0 : TorusVertex w h → Fin d) v s u ≠ 0) = plaquettesOf v := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, plaquettesOf]
    refine ⟨fun ⟨u, hu, hne⟩ ↦ ?_, fun hv ↦ ⟨v, hv, by simp [hs]⟩⟩
    by_cases huv : u = v
    · rwa [← huv]
    · exact absurd (by simp [huv]) hne
  unfold plaquetteEnergy; rw [heq, card_plaquettesOf]

private theorem plaquetteEnergy_ge_five_of_two_ne_zero {w h d : ℕ} [NeZero w] [NeZero h]
    [Fact (2 < w)] [Fact (2 < h)] [NeZero d] {σ : TorusVertex w h → Fin d}
    {p₁ p₂ : TorusVertex w h} (hne : p₁ ≠ p₂) (h₁ : σ p₁ ≠ 0) (h₂ : σ p₂ ≠ 0) :
    5 ≤ plaquetteEnergy w h σ := by
  have : Fact (1 < w) := ⟨by have := Fact.out (p := 2 < w); omega⟩
  have : Fact (1 < h) := ⟨by have := Fact.out (p := 2 < h); omega⟩
  have hpair_inj : ∀ {n : ℕ} [NeZero n] [Fact (2 < n)] (x y : ZMod n),
      ({x, x - 1} : Finset (ZMod n)) = {y, y - 1} → x = y := by
    intro n _ _ x y hxy
    have hx := hxy ▸ Finset.mem_insert_self x ({x - 1} : Finset (ZMod n))
    have hy := hxy.symm ▸ Finset.mem_insert_self y ({y - 1} : Finset (ZMod n))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | hx
    · rfl
    · rcases hy with rfl | hy
      · rfl
      · exfalso
        have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination hx + hy
        exact zmod_natCast_ne_zero (n := n) (k := 2) (by decide) (Fact.out (p := 2 < n)) h2
  have hneP : plaquettesOf p₁ ≠ plaquettesOf p₂ := by
    intro heq; rw [plaquettesOf_eq, plaquettesOf_eq] at heq
    have hx := congrArg (Finset.image Prod.fst) heq
    have hy := congrArg (Finset.image Prod.snd) heq
    rw [Finset.product_image_fst (Finset.insert_nonempty _ _),
      Finset.product_image_fst (Finset.insert_nonempty _ _)] at hx
    rw [Finset.product_image_snd (Finset.insert_nonempty _ _),
      Finset.product_image_snd (Finset.insert_nonempty _ _)] at hy
    exact hne (Prod.ext (hpair_inj p₁.1 p₂.1 hx) (hpair_inj p₁.2 p₂.2 hy))
  obtain ⟨q₂, hq₂, hq₂_not⟩ := Finset.not_subset.mp fun hsub ↦
    hneP (Finset.eq_of_subset_of_card_le hsub (by rw [card_plaquettesOf, card_plaquettesOf])).symm
  calc 5 = (insert q₂ (plaquettesOf p₁)).card := by
        rw [Finset.card_insert_of_notMem hq₂_not, card_plaquettesOf]
    _ ≤ plaquetteEnergy w h σ := Finset.card_le_card <| Finset.insert_subset_iff.mpr
        ⟨plaquettesOf_subset_excited h₂ hq₂, plaquettesOf_subset_excited h₁⟩

private theorem plaquetteEnergy_two_two {d : ℕ} [NeZero d] {σ : TorusVertex 2 2 → Fin d}
    (hσ : σ ≠ 0) : plaquetteEnergy 2 2 σ = 4 := by
  obtain ⟨v, hv⟩ : ∃ v, σ v ≠ 0 := by by_contra hall; push Not at hall; exact hσ (funext hall)
  have hfull (q : TorusVertex 2 2) : v ∈ torusLabelledPlaquetteRegion q := by
    have : Fact (1 < 2) := ⟨by decide⟩
    rw [Finset.eq_univ_of_card (torusLabelledPlaquetteRegion q)
      (by rw [torusLabelledPlaquetteRegion_card]; rfl)]
    exact Finset.mem_univ v
  unfold plaquetteEnergy
  rw [Finset.filter_true_of_mem fun q _ ↦ ⟨v, hfull q, hv⟩, Finset.card_univ]; rfl

private theorem plaquetteEnergy_two_adj_horiz {w h d : ℕ} [NeZero w] [NeZero h]
    [Fact (1 < w)] [Fact (1 < h)] [NeZero d] (u : TorusVertex w h) {s : Fin d} (hs : s ≠ 0) :
    let σ := Function.update (Function.update (0 : TorusVertex w h → Fin d) u s) (u.1 + 1, u.2) s
    (w = 2 → plaquetteEnergy w h σ = 4) ∧ (3 ≤ w → plaquetteEnergy w h σ = 6) := by
  dsimp only
  let u' : TorusVertex w h := (u.1 + 1, u.2)
  let σ : TorusVertex w h → Fin d := Function.update (Function.update 0 u s) u' s
  have hfilt : Finset.univ.filter (fun q : TorusVertex w h ↦
      ∃ v ∈ torusLabelledPlaquetteRegion q, σ v ≠ 0) =
      ({u.1 - 1, u.1, u.1 + 1} : Finset (ZMod w)) ×ˢ ({u.2, u.2 - 1} : Finset (ZMod h)) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsupp (v : TorusVertex w h) : σ v ≠ 0 ↔ v = u ∨ v = u' := by
      by_cases h1 : v = u'
      · simp [σ, h1, hs]
      · by_cases h2 : v = u
        · subst h2; simp [σ, h1, hs]
        · simp [σ, h1, h2]
    have hq1 : (∃ v ∈ torusLabelledPlaquetteRegion q, σ v ≠ 0) ↔
        q ∈ plaquettesOf u ∪ plaquettesOf u' := by
      simp only [Finset.mem_union, plaquettesOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨v, hv, hne⟩ ↦ by
          rcases (hsupp v).mp hne with rfl | rfl
          · exact Or.inl hv
          · exact Or.inr hv,
        fun hq ↦ by rcases hq with hu | hu'
                    · exact ⟨u, hu, (hsupp u).mpr (Or.inl rfl)⟩
                    · exact ⟨u', hu', (hsupp u').mpr (Or.inr rfl)⟩⟩
    rw [hq1, plaquettesOf_eq, plaquettesOf_eq]
    simp only [u', Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      add_sub_cancel_right, ← or_and_right]
    exact and_congr_left fun _ ↦ by clear hsupp hq1; tauto
  have hcard_eq : plaquetteEnergy w h σ =
      ({u.1 - 1, u.1, u.1 + 1} : Finset (ZMod w)).card * 2 := by
    unfold plaquetteEnergy; rw [hfilt, Finset.card_product, Finset.card_pair (zmod_ne_sub_one u.2)]
  constructor
  · intro hw2; subst hw2; rw [hcard_eq]
    have h2 : u.1 + 1 = u.1 - 1 := by have h0 : (2 : ZMod 2) = 0 := rfl; linear_combination h0
    rw [h2, show ({u.1 - 1, u.1, u.1 - 1} : Finset (ZMod 2)) = {u.1, u.1 - 1} by ext x; simp,
      Finset.card_pair (zmod_ne_sub_one u.1)]
  · intro hw3; rw [hcard_eq]
    have h12 : u.1 - 1 ≠ u.1 := (zmod_ne_sub_one u.1).symm
    have h23 : u.1 ≠ u.1 + 1 := fun h ↦
      zmod_natCast_ne_zero (n := w) (k := 1) one_pos (by omega)
        (by push_cast; linear_combination -h)
    have h13 : u.1 - 1 ≠ u.1 + 1 := fun h ↦
      zmod_natCast_ne_zero (n := w) (k := 2) (by decide) (by omega)
        (by push_cast; linear_combination -h)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

private theorem fin2_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

private theorem disjoint_plaquettesOf_tiled_horiz {w h : ℕ} [NeZero w] [NeZero h]
    [Fact (1 < w)] [Fact (1 < h)] (hw3 : 3 ≤ w) (u : TorusVertex w h) (i₁ i₂ : Fin 4)
    (hbad : (kitaevCornerEquiv i₁).1 = 0 ∨ (kitaevCornerEquiv i₂).1 = 1) :
    Disjoint
      (plaquettesOf (kitaevPeriodicTilingEquiv (width := w) (height := h) (u, i₁)))
      (plaquettesOf
        (kitaevPeriodicTilingEquiv (width := w) (height := h) ((u.1 + 1, u.2), i₂))) := by
  let p₁ := kitaevPeriodicTilingEquiv (width := w) (height := h) (u, i₁)
  let p₂ := kitaevPeriodicTilingEquiv (width := w) (height := h) ((u.1 + 1, u.2), i₂)
  have hstep0 (x : ZMod w) :
      kitaevDoubleCoordinateEquiv w (x, 0) + 1 = kitaevDoubleCoordinateEquiv w (x, 1) := by
    simp only [kitaevDoubleCoordinateEquiv_apply, Fin.val_zero, Fin.val_one, Nat.cast_add,
      Nat.cast_one, zero_add]; ring
  have hstep1 (x : ZMod w) :
      kitaevDoubleCoordinateEquiv w (x, 1) + 1 = kitaevDoubleCoordinateEquiv w (x + 1, 0) := by
    have hval : (x + 1).val = (x.val + 1) % w := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_one, ← Nat.cast_add]
      exact ZMod.val_natCast _ _
    rw [kitaevDoubleCoordinateEquiv_apply, kitaevDoubleCoordinateEquiv_apply, hval]
    simp only [Fin.val_zero, Fin.val_one, zero_add]
    by_cases hlt : x.val + 1 < w
    · rw [Nat.mod_eq_of_lt hlt]; push_cast; ring
    · have heq : x.val + 1 = w := by have := ZMod.val_lt x; omega
      rw [heq, Nat.mod_self, mul_zero, Nat.cast_zero]
      calc ((1 + 2 * x.val : ℕ) : ZMod (w * 2)) + 1 =
            ((2 * (x.val + 1) : ℕ) : ZMod (w * 2)) := by push_cast; ring
        _ = 0 := by rw [heq, mul_comm]; exact ZMod.natCast_self _
  have hxrel : p₂.1 = p₁.1 + 2 ∨ p₂.1 = p₁.1 + 3 := by
    have hp₁ : p₁.1 = kitaevDoubleCoordinateEquiv w (u.1, (kitaevCornerEquiv i₁).1) := rfl
    have hp₂ : p₂.1 = kitaevDoubleCoordinateEquiv w (u.1 + 1, (kitaevCornerEquiv i₂).1) := rfl
    rw [hp₁, hp₂]
    rcases fin2_eq_zero_or_one (kitaevCornerEquiv i₁).1 with h1 | h1 <;>
      rcases fin2_eq_zero_or_one (kitaevCornerEquiv i₂).1 with h2 | h2
    · rw [h1, h2]; left; rw [← hstep1 u.1, ← hstep0 u.1]; ring
    · rw [h1, h2]; right; rw [← hstep0 (u.1 + 1), ← hstep1 u.1, ← hstep0 u.1]; ring
    · simp [h1, h2] at hbad
    · rw [h1, h2]; left; rw [← hstep0 (u.1 + 1), ← hstep1 u.1]; ring
  rw [Finset.disjoint_left]; intro q hq₁ hq₂; rw [plaquettesOf_eq] at hq₁ hq₂
  have h1 := (Finset.mem_product.mp hq₁).1; have h2 := (Finset.mem_product.mp hq₂).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have hne (k : ℕ) (hk0 : 0 < k) (hk4 : k ≤ 4) : (k : ZMod (w * 2)) ≠ 0 :=
    zmod_natCast_ne_zero hk0 (by omega)
  rcases hxrel with hx | hx <;> rw [hx] at h2 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2
  all_goals first
    | exact hne 1 (by decide) (by decide) (by push_cast; linear_combination h1 - h2)
    | exact hne 2 (by decide) (by decide) (by push_cast; linear_combination h1 - h2)
    | exact hne 3 (by decide) (by decide) (by push_cast; linear_combination h1 - h2)
    | exact hne 4 (by decide) (by decide) (by push_cast; linear_combination h1 - h2)

end PlaquetteEnergyCombinatorics

/-! ### No-Go Theorem B: arbitrary-unitary obstruction at `w = h = 2`, `d ≥ 3` -/

section ArbitraryUnitaryNoGo

local instance : Fact (1 < 2) := ⟨by decide⟩
local instance : Fact (1 < 4) := ⟨by decide⟩
local instance : Fact (2 < 4) := ⟨by decide⟩

/-- **Arbitrary-unitary canonical plaquette-projector no-go (`w = h = 2`, all `d ≥ 3`):**
for the regular `Unit`-isometric product tensor `trivialProductTensor d`, no unitary matrix `M`
of any circuit depth (with any finite ancilla space `Anc`) and no ancilla matrix `H_anc`
satisfies `M H_f M† = H_c ⊗ 1 + 1 ⊗ H_anc`, because `dim ker(H_c - 4I) = d^4 - 1 > 16(d - 1) =
dim ker(H_f - 4I)`. Source: SCP10, Section 5 and Observation 6.6. -/
theorem not_exists_unitary_conj_plaquetteProjector_two_by_two
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Anc : Type*} [Fintype Anc] [DecidableEq Anc] :
    let aC : Unit → Unit → Unit → Unit → Fin d → ℂ :=
      fun t r d' l ↦ trivialProductTensor d ![t, r, d', l]
    let Hf := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex 4 4 ↦ Fin d)
      torusLabelledPlaquetteRegion
      (torusLabelledPlaquetteProjector (width := 4) (height := 4) aC)).hamiltonian
    let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex 2 2 ↦ Fin d)
      torusLabelledPlaquetteRegion
      (torusLabelledPlaquetteProjector (width := 2) (height := 2) aC)).hamiltonian
    ¬ ∃ (M : Matrix ((TorusVertex 2 2 → Fin d) × Anc) (TorusVertex 4 4 → Fin d) ℂ)
        (Hanc : Matrix Anc Anc ℂ),
        M.IsUnitaryBetween ∧
          M * Hf * Mᴴ =
            Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 Hanc := by
  dsimp only; rintro ⟨M, Hanc, hM, heq⟩
  set Hf := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex 4 4 ↦ Fin d)
    torusLabelledPlaquetteRegion (torusLabelledPlaquetteProjector (width := 4) (height := 4)
      (fun t r d' l ↦ trivialProductTensor d ![t, r, d', l]))).hamiltonian
  set Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex 2 2 ↦ Fin d)
    torusLabelledPlaquetteRegion (torusLabelledPlaquetteProjector (width := 2) (height := 2)
      (fun t r d' l ↦ trivialProductTensor d ![t, r, d', l]))).hamiltonian
  have hHf_diag : Hf = Matrix.diagonal (fun τ ↦ (plaquetteEnergy 4 4 τ : ℂ)) :=
    hamiltonian_trivialProduct_eq_diagonal
  have hHc_diag : Hc = Matrix.diagonal (fun σ ↦ (plaquetteEnergy 2 2 σ : ℂ)) :=
    hamiltonian_trivialProduct_eq_diagonal
  obtain ⟨_, Ω, hΩ_norm, _, hHancΩ⟩ :=
    exists_ancillaGroundState_of_unitary_conj_tensorSum (f₀ := 0) (c₀ := 0) hM
      (by rw [hHf_diag]; exact Matrix.PosSemidef.diagonal fun _ ↦ Nat.cast_nonneg _)
      (by rw [hHc_diag]; exact Matrix.PosSemidef.diagonal fun _ ↦ Nat.cast_nonneg _)
      (funext fun τ ↦ by rw [hHf_diag, Matrix.mulVec_diagonal]; by_cases h : τ = 0 <;>
        simp [h, plaquetteEnergy_zero])
      (funext fun σ ↦ by rw [hHc_diag, Matrix.mulVec_diagonal]; by_cases h : σ = 0 <;>
        simp [h, plaquetteEnergy_zero])
      (fun u hu σ hσ ↦ by
        have h := congrFun hu σ
        rw [hHc_diag, Matrix.mulVec_diagonal, plaquetteEnergy_two_two hσ] at h; simpa using h) heq
  let E4 : Submodule ℂ ((TorusVertex 4 4 → Fin d) → ℂ) :=
    LinearMap.ker (Matrix.mulVecLin (Hf - (4 : ℂ) • 1))
  let F4 : Submodule ℂ (((TorusVertex 2 2 → Fin d) × Anc) → ℂ) :=
    LinearMap.ker (Matrix.mulVecLin (M * Hf * Mᴴ - (4 : ℂ) • 1))
  let e : ((TorusVertex 4 4 → Fin d) → ℂ) ≃ₗ[ℂ] (((TorusVertex 2 2 → Fin d) × Anc) → ℂ) :=
    { Matrix.mulVecLin M with
      invFun := Matrix.mulVecLin Mᴴ
      left_inv := fun v ↦ by
        change Mᴴ *ᵥ (M *ᵥ v) = v; rw [Matrix.mulVec_mulVec, hM.1, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change M *ᵥ (Mᴴ *ᵥ v) = v; rw [Matrix.mulVec_mulVec, hM.2, Matrix.one_mulVec] }
  have hmap : Submodule.map e.toLinearMap E4 = F4 := by
    ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, E4, F4, LinearEquiv.coe_toLinearMap]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ?_, fun hy ↦ ⟨Mᴴ *ᵥ y, ?_, by
      change M *ᵥ (Mᴴ *ᵥ y) = y; rw [Matrix.mulVec_mulVec, hM.2, Matrix.one_mulVec]⟩⟩
    · have hx0 : (Hf - (4 : ℂ) • 1) *ᵥ x = 0 := hx
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hx0
      change (M * Hf * Mᴴ - (4 : ℂ) • 1) *ᵥ (M *ᵥ x) = 0
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc (M * Hf), hM.1, Matrix.mul_one, ← Matrix.mulVec_mulVec,
        sub_eq_zero.mp hx0, Matrix.mulVec_smul, sub_self]
    · have hy0 : (M * Hf * Mᴴ - (4 : ℂ) • 1) *ᵥ y = 0 := hy
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hy0
      have hmul := congrArg (Mᴴ *ᵥ ·) (sub_eq_zero.mp hy0)
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc Mᴴ, ← Matrix.mul_assoc Mᴴ, hM.1,
        Matrix.one_mul, Matrix.mulVec_smul] at hmul
      change (Hf - (4 : ℂ) • 1) *ᵥ (Mᴴ *ᵥ y) = 0
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, hmul,
        sub_self]
  have hfin_eq : Module.finrank ℂ F4 = Module.finrank ℂ E4 := by
    rw [← hmap, LinearEquiv.finrank_map_eq]
  let nzC := {σ : TorusVertex 2 2 → Fin d // σ ≠ 0}
  let vF : nzC → F4 := fun σ ↦
    ⟨(physicalStateProduct (EuclideanSpace.basisFun _ ℂ σ.val) Ω).ofLp, by
      change (M * Hf * Mᴴ - (4 : ℂ) • 1) *ᵥ _ = 0
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heq, hHc_diag,
        tensorSum_diagonal_eigenvector _ hHancΩ σ.val, plaquetteEnergy_two_two σ.property]; simp⟩
  have hli : LinearIndependent ℂ vF := by
    rw [Fintype.linearIndependent_iff]; intro g hg σ
    obtain ⟨r, hr⟩ : ∃ r : Anc, Ω.ofLp r ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : Ω = 0 := WithLp.ofLp_injective 2 (funext hall); simp [h0] at hΩ_norm
    have hval := congrFun (congrArg Subtype.val hg) (σ.val, r)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, vF, physicalStateProduct, EuclideanSpace.basisFun_apply, ZeroMemClass.coe_zero,
      Pi.zero_apply] at hval
    rw [Finset.sum_eq_single σ (fun τ _ hτ ↦ by
      simp [show σ.val ≠ τ.val from fun h ↦ hτ (Subtype.ext h.symm)]) (by simp)] at hval
    have h1 : (EuclideanSpace.single σ.val (1 : ℂ)).ofLp σ.val = 1 := by simp
    rw [h1, one_mul] at hval; exact (mul_eq_zero.mp hval).resolve_right hr
  have hlow : d ^ 4 - 1 ≤ Module.finrank ℂ F4 := by
    have hcard : Fintype.card nzC = d ^ 4 - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin]
      simp [TorusVertex, ZMod.card]
    simpa only [tsub_le_iff_right, ge_iff_le, hcard] using hli.fintype_card_le_finrank
  let S1 := Finset.univ.filter fun τ : TorusVertex 4 4 → Fin d ↦ plaquetteEnergy 4 4 τ = 4
  have hE4_le : Module.finrank ℂ E4 ≤ S1.card := by
    let φ : E4 →ₗ[ℂ] ({τ // τ ∈ S1} → ℂ) :=
      { toFun := fun x τ ↦ x.val τ.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun x hx ↦
      Subtype.ext <| funext fun τ ↦ by
        by_cases h4 : plaquetteEnergy 4 4 τ = 4
        · exact congrFun hx ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩⟩
        · have hx0 : (Hf - (4 : ℂ) • 1) *ᵥ x.val = 0 := x.property
          have h0 := congrFun hx0 τ
          rw [hHf_diag, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
            Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at h0
          exact (mul_eq_zero.mp (by simpa [sub_mul] using h0)).resolve_left
            (sub_ne_zero.mpr (by exact_mod_cast h4))
    simpa only [ge_iff_le, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hinj
  have hS1_le : S1.card ≤ 16 * (d - 1) := by
    let f : TorusVertex 4 4 × {s : Fin d // s ≠ 0} → (TorusVertex 4 4 → Fin d) :=
      fun p ↦ Function.update 0 p.1 p.2.val
    have hsub : S1 ⊆ Finset.univ.image f := fun τ hτ ↦ by
      have h4 : plaquetteEnergy 4 4 τ = 4 := (Finset.mem_filter.mp hτ).2
      have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, plaquetteEnergy_zero] at h4; omega
      obtain ⟨p, hp⟩ : ∃ p, τ p ≠ 0 := by by_contra hall; push Not at hall; exact hτ0 (funext hall)
      refine Finset.mem_image.mpr ⟨(p, ⟨τ p, hp⟩), Finset.mem_univ _, funext fun q ↦ ?_⟩
      by_cases hqp : q = p
      · simp [f, hqp]
      · simp only [f, Function.update_of_ne hqp, Pi.zero_apply]; by_contra hq
        have := plaquetteEnergy_ge_five_of_two_ne_zero (Ne.symm hqp) hp (Ne.symm hq); omega
    calc S1.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (TorusVertex 4 4 × {s : Fin d // s ≠ 0})).card :=
          Finset.card_image_le
      _ = 16 * (d - 1) := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_fin]
          simp [TorusVertex, ZMod.card]
  have hd2 : 9 ≤ d * d := Nat.mul_le_mul hd hd
  have hd3 : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd
  have h16 : 16 * d < d ^ 4 := by
    have hd4 := Nat.mul_le_mul_right (d * d) hd2
    rw [show d ^ 4 = (d * d) * (d * d) by ring]
    omega
  omega

end ArbitraryUnitaryNoGo

/-! ### No-Go Theorem A: universal depth-1 obstruction for all `w, h ≥ 2`, `d ≥ 2` -/

section UniversalDepthOneNoGo

variable {w h : ℕ} [NeZero w] [NeZero h] [Fact (1 < w)] [Fact (1 < h)]
local instance : Fact (1 < w * 2) := ⟨by have := Fact.out (p := 1 < w); omega⟩
local instance : Fact (1 < h * 2) := ⟨by have := Fact.out (p := 1 < h); omega⟩

/-- There is no family of vectors `φ v s` on the four sites of each block, all nonzero and with
`φ v 0` the all-zero basis vector, such that every fine configuration on which the product of the
vectors `φ v (σ v)` is nonzero has the plaquette energy of the coarse configuration `σ`. -/
private theorem false_of_plaquetteEnergy_eq_of_prod_ne_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (φ : TorusVertex w h → Fin d → (Fin 4 → Fin d) → ℂ)
    (hφ_zero : ∀ v, φ v 0 = Pi.single (0 : Fin 4 → Fin d) 1)
    (hφ_ne_zero : ∀ v s, ∃ τ : Fin 4 → Fin d, φ v s τ ≠ 0)
    (henergy_match : ∀ (σc : TorusVertex w h → Fin d) (η : TorusVertex (w * 2) (h * 2) → Fin d),
      (∏ v : TorusVertex w h, φ v (σc v) (fun i ↦ η (kitaevPeriodicTilingEquiv (v, i)))) ≠ 0 →
      plaquetteEnergy (w * 2) (h * 2) η = plaquetteEnergy w h σc) : False := by
  have : Fact (2 < w * 2) := ⟨by have := Fact.out (p := 1 < w); omega⟩
  have : Fact (2 < h * 2) := ⟨by have := Fact.out (p := 1 < h); omega⟩
  let tile := kitaevPeriodicTilingEquiv (width := w) (height := h)
  let s₁ : Fin d := ⟨1, by omega⟩
  have hs₁ : s₁ ≠ 0 := fun hz ↦ by have := congrArg Fin.val hz; simp [s₁] at this
  have hwt1 (v : TorusVertex w h) (τ : Fin 4 → Fin d) (hτ : φ v s₁ τ ≠ 0) :
      ∃ i : Fin 4, τ i ≠ 0 ∧ ∀ j ≠ i, τ j = 0 := by
    let η : TorusVertex (w * 2) (h * 2) → Fin d :=
      fun p ↦ if (tile.symm p).1 = v then τ (tile.symm p).2 else 0
    have hblk (u : TorusVertex w h) : (fun i ↦ η (tile (u, i))) = if u = v then τ else 0 :=
      funext fun i ↦ by by_cases hu : u = v <;> simp [η, hu]
    have hne : (∏ u : TorusVertex w h,
        φ u (Function.update (0 : TorusVertex w h → Fin d) v s₁ u) (fun i ↦ η (tile (u, i)))) ≠
        0 := by
      rw [Finset.prod_eq_single v (fun u _ huv ↦ by simp [huv, hblk, hφ_zero]) (by simp)]
      simpa [hblk] using hτ
    have hE4 : plaquetteEnergy (w * 2) (h * 2) η = 4 :=
      (henergy_match (Function.update 0 v s₁) η hne).trans (plaquetteEnergy_update_single v hs₁)
    have hτ0 : τ ≠ 0 := fun hz ↦ by
      subst hz; have hη0 : η = 0 := funext fun p ↦ by simp [η]
      rw [hη0, plaquetteEnergy_zero] at hE4; omega
    obtain ⟨i, hi⟩ : ∃ i, τ i ≠ 0 := by by_contra hall; push Not at hall; exact hτ0 (funext hall)
    refine ⟨i, hi, fun j hji ↦ ?_⟩; by_contra hj
    have := plaquetteEnergy_ge_five_of_two_ne_zero (σ := η) (p₁ := tile (v, i)) (p₂ := tile (v, j))
      (fun he ↦ hji (Prod.mk.inj (tile.injective he)).2.symm)
      (by simpa [η] using hi) (by simpa [η] using hj); omega
  let twoCfg (u : TorusVertex w h) (τ₁ τ₂ : Fin 4 → Fin d) : TorusVertex (w * 2) (h * 2) → Fin d :=
    fun p ↦ if (tile.symm p).1 = u then τ₁ (tile.symm p).2
      else if (tile.symm p).1 = (u.1 + 1, u.2) then τ₂ (tile.symm p).2 else 0
  have htwo_energy (u : TorusVertex w h) (τ₁ τ₂ : Fin 4 → Fin d) (hτ₁ : φ u s₁ τ₁ ≠ 0)
      (hτ₂ : φ (u.1 + 1, u.2) s₁ τ₂ ≠ 0) :
      u ≠ (u.1 + 1, u.2) ∧ plaquetteEnergy (w * 2) (h * 2) (twoCfg u τ₁ τ₂) =
        plaquetteEnergy w h (Function.update (Function.update 0 u s₁) (u.1 + 1, u.2) s₁) := by
    let u' : TorusVertex w h := (u.1 + 1, u.2)
    have hu_ne : u ≠ u' := fun he ↦
      zmod_ne_sub_one (n := w) u.1 (by have hx := congrArg Prod.fst he; linear_combination -hx)
    have hne : (∏ v : TorusVertex w h,
        φ v (Function.update (Function.update (0 : TorusVertex w h → Fin d) u s₁) u' s₁ v)
        (fun i ↦ twoCfg u τ₁ τ₂ (tile (v, i)))) ≠ 0 := by
      rw [← Finset.prod_subset (s₁ := {u, u'}) (Finset.subset_univ _)]
      · rw [Finset.prod_pair hu_ne]
        have h1 : (fun i ↦ twoCfg u τ₁ τ₂ (tile (u, i))) = τ₁ := funext fun i ↦ by simp [twoCfg]
        have h2 : (fun i ↦ twoCfg u τ₁ τ₂ (tile (u', i))) = τ₂ :=
          funext fun i ↦ by simp [twoCfg, u', hu_ne.symm]
        simpa [h1, h2, hu_ne] using mul_ne_zero hτ₁ hτ₂
      · intro v _ hv; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        have h0 : (fun i ↦ twoCfg u τ₁ τ₂ (tile (v, i))) = 0 :=
          funext fun i ↦ by simp [twoCfg, u', hv.1, hv.2]
        simp [hv.1, hv.2, h0, hφ_zero]
    exact ⟨hu_ne, henergy_match _ (twoCfg u τ₁ τ₂) hne⟩
  by_cases hw2 : w = 2
  · let u : TorusVertex w h := (0, 0)
    obtain ⟨τ₁, hτ₁⟩ := hφ_ne_zero u s₁; obtain ⟨τ₂, hτ₂⟩ := hφ_ne_zero (u.1 + 1, u.2) s₁
    obtain ⟨i₁, hi₁, _⟩ := hwt1 u τ₁ hτ₁; obtain ⟨i₂, hi₂, _⟩ := hwt1 (u.1 + 1, u.2) τ₂ hτ₂
    obtain ⟨hu_ne, hE⟩ := htwo_energy u τ₁ τ₂ hτ₁ hτ₂
    have hE4 : plaquetteEnergy (w * 2) (h * 2) (twoCfg u τ₁ τ₂) = 4 :=
      hE.trans ((plaquetteEnergy_two_adj_horiz u hs₁).1 hw2)
    have h5 := plaquetteEnergy_ge_five_of_two_ne_zero (σ := twoCfg u τ₁ τ₂)
      (p₁ := tile (u, i₁)) (p₂ := tile ((u.1 + 1, u.2), i₂))
      (fun he ↦ hu_ne (Prod.mk.inj (tile.injective he)).1)
      (by simpa [twoCfg] using hi₁) (by simpa [twoCfg, hu_ne.symm] using hi₂)
    omega
  · have hw3 : 3 ≤ w := by have := Fact.out (p := 1 < w); omega
    have hpair_col (u : TorusVertex w h) (τ₁ τ₂ : Fin 4 → Fin d) (hτ₁ : φ u s₁ τ₁ ≠ 0)
        (hτ₂ : φ (u.1 + 1, u.2) s₁ τ₂ ≠ 0) {i₁ i₂ : Fin 4} (hi₁ : τ₁ i₁ ≠ 0) (hi₂ : τ₂ i₂ ≠ 0) :
        (kitaevCornerEquiv i₁).1 = 1 ∧ (kitaevCornerEquiv i₂).1 = 0 := by
      obtain ⟨hu_ne, hE⟩ := htwo_energy u τ₁ τ₂ hτ₁ hτ₂
      have hE6 : plaquetteEnergy (w * 2) (h * 2) (twoCfg u τ₁ τ₂) = 6 :=
        hE.trans ((plaquetteEnergy_two_adj_horiz u hs₁).2 hw3)
      by_contra hnot
      have hbad : (kitaevCornerEquiv i₁).1 = 0 ∨ (kitaevCornerEquiv i₂).1 = 1 := by
        have h1 := fin2_eq_zero_or_one (kitaevCornerEquiv i₁).1
        have h2 := fin2_eq_zero_or_one (kitaevCornerEquiv i₂).1
        exact h1.imp_right fun h1 ↦ h2.resolve_left fun h2 ↦ hnot ⟨h1, h2⟩
      have hdisj := disjoint_plaquettesOf_tiled_horiz hw3 u i₁ i₂ hbad
      have h8 : 8 ≤ plaquetteEnergy (w * 2) (h * 2) (twoCfg u τ₁ τ₂) := by
        calc 8 = (plaquettesOf (tile (u, i₁))).card +
              (plaquettesOf (tile ((u.1 + 1, u.2), i₂))).card := by
                rw [card_plaquettesOf, card_plaquettesOf]
          _ = (plaquettesOf (tile (u, i₁)) ∪ plaquettesOf (tile ((u.1 + 1, u.2), i₂))).card :=
              (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ plaquetteEnergy (w * 2) (h * 2) (twoCfg u τ₁ τ₂) :=
              Finset.card_le_card <| Finset.union_subset
                (plaquettesOf_subset_excited (by simpa [twoCfg] using hi₁))
                (plaquettesOf_subset_excited (by simpa [twoCfg, hu_ne.symm] using hi₂))
      omega
    obtain ⟨τ₀, hτ₀⟩ := hφ_ne_zero ((0 : ZMod w), (0 : ZMod h)) s₁
    obtain ⟨τ₁, hτ₁⟩ := hφ_ne_zero ((1 : ZMod w), (0 : ZMod h)) s₁
    obtain ⟨τ₂, hτ₂⟩ := hφ_ne_zero ((2 : ZMod w), (0 : ZMod h)) s₁
    obtain ⟨i₀, hi₀, _⟩ := hwt1 ((0 : ZMod w), (0 : ZMod h)) τ₀ hτ₀
    obtain ⟨i₁, hi₁, _⟩ := hwt1 ((1 : ZMod w), (0 : ZMod h)) τ₁ hτ₁
    obtain ⟨i₂, hi₂, _⟩ := hwt1 ((2 : ZMod w), (0 : ZMod h)) τ₂ hτ₂
    have hL := (hpair_col (0, 0) τ₀ τ₁ hτ₀ (by simpa using hτ₁) hi₀ hi₁).2
    have hR := (hpair_col (1, 0) τ₁ τ₂ hτ₁ (by simpa [one_add_one_eq_two] using hτ₂) hi₁ hi₂).1
    exact absurd (hL.symm.trans hR) (by decide)

/-- **Universal depth-1 canonical plaquette-projector no-go (all `w, h ≥ 2`, all `d ≥ 2`):**
for the regular `Unit`-isometric product tensor `trivialProductTensor d`, no site-dependent
depth-1 blockwise unitary `Uloc` and no ancilla operator `H_anc` satisfies
`M H_f M† = H_c ⊗ 1 + 1 ⊗ H_anc`. Source: SCP10, Section 5 and Observation 6.6. -/
theorem not_exists_depthOne_conj_plaquetteProjector {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    let aC : Unit → Unit → Unit → Unit → Fin d → ℂ :=
      fun t r d' l ↦ trivialProductTensor d ![t, r, d', l]
    let Hf := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex (w * 2) (h * 2) ↦ Fin d)
      torusLabelledPlaquetteRegion
      (torusLabelledPlaquetteProjector (width := w * 2) (height := h * 2) aC)).hamiltonian
    let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin d)
      torusLabelledPlaquetteRegion
      (torusLabelledPlaquetteProjector (width := w) (height := h) aC)).hamiltonian
    ¬ ∃ (Uloc : TorusVertex w h → Matrix.unitaryGroup (Fin 4 → Fin d) ℂ)
        (Hanc : Matrix (TorusVertex w h → Fin 3 → Fin d)
          (TorusVertex w h → Fin 3 → Fin d) ℂ),
        let M := twoByTwoDepthOneRenormMatrix
          (kitaevPeriodicTilingEquiv (width := w) (height := h)) Uloc
        M * Hf * Mᴴ =
          Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 Hanc := by
  dsimp only; rintro ⟨Uloc, Hanc, heq⟩
  let tile := kitaevPeriodicTilingEquiv (width := w) (height := h)
  let M := twoByTwoDepthOneRenormMatrix tile Uloc
  have hM : M.IsUnitaryBetween := twoByTwoDepthOneRenormMatrix_isUnitaryBetween tile Uloc
  set Hf := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex (w * 2) (h * 2) ↦ Fin d)
    torusLabelledPlaquetteRegion (torusLabelledPlaquetteProjector (width := w * 2)
      (height := h * 2) (fun t r d' l ↦ trivialProductTensor d ![t, r, d', l]))).hamiltonian
  set Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin d)
    torusLabelledPlaquetteRegion (torusLabelledPlaquetteProjector (width := w) (height := h)
      (fun t r d' l ↦ trivialProductTensor d ![t, r, d', l]))).hamiltonian
  have hHf_diag : Hf = Matrix.diagonal (fun η ↦ (plaquetteEnergy (w * 2) (h * 2) η : ℂ)) :=
    hamiltonian_trivialProduct_eq_diagonal
  have hHc_diag : Hc = Matrix.diagonal (fun σ ↦ (plaquetteEnergy w h σ : ℂ)) :=
    hamiltonian_trivialProduct_eq_diagonal
  obtain ⟨_, Ω, hΩ_norm, hM0, hHancΩ⟩ :=
    exists_ancillaGroundState_of_unitary_conj_tensorSum (f₀ := 0) (c₀ := 0) hM
      (by rw [hHf_diag]; exact Matrix.PosSemidef.diagonal fun _ ↦ Nat.cast_nonneg _)
      (by rw [hHc_diag]; exact Matrix.PosSemidef.diagonal fun _ ↦ Nat.cast_nonneg _)
      (funext fun η ↦ by rw [hHf_diag, Matrix.mulVec_diagonal]; by_cases hη : η = 0 <;>
        simp [hη, plaquetteEnergy_zero])
      (funext fun σ ↦ by rw [hHc_diag, Matrix.mulVec_diagonal]; by_cases hσ : σ = 0 <;>
        simp [hσ, plaquetteEnergy_zero])
      (fun u hu σ hσ ↦ by
        have h0 := congrFun hu σ; rw [hHc_diag, Matrix.mulVec_diagonal] at h0
        exact (mul_eq_zero.mp (by simpa using h0)).resolve_left
          (Nat.cast_ne_zero.mpr (mt (plaquetteEnergy_eq_zero_iff σ).mp hσ))) heq
  let U (v : TorusVertex w h) : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ := Uloc v
  let ω (v : TorusVertex w h) (r : Fin 3 → Fin d) : ℂ := U v (Fin.cons 0 r) 0
  have hΩ_prod (rA : TorusVertex w h → Fin 3 → Fin d) :
      Ω.ofLp rA = ∏ v : TorusVertex w h, ω v (rA v) := by
    have hL : (M *ᵥ Pi.single (0 : TorusVertex (w * 2) (h * 2) → Fin d) 1) (0, rA) =
        ∏ v : TorusVertex w h, ω v (rA v) := by
      rw [Matrix.mulVec_single_one]
      exact (twoByTwoDepthOneRenormMatrix_apply tile Uloc (0, rA) 0).trans rfl
    simpa only [physicalStateProduct, EuclideanSpace.basisFun_apply, PiLp.single_apply, ite_mul,
      one_mul, zero_mul, ↓reduceIte, hL] using
      (congrFun hM0 (0, rA)).symm
  have hU_mul (v : TorusVertex w h) : (U v)ᴴ * U v = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp
        (Uloc v).property
  have hcol_norm (v : TorusVertex w h) :
      (∑ s : Fin d, ∑ r : Fin 3 → Fin d, ‖U v (Fin.cons s r) 0‖ ^ 2) = 1 := by
    have h00 := congrArg Complex.re (congrFun (congrFun (hU_mul v) 0) 0)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re,
      ← (twoByTwoBlockSplitEquiv (Fin d)).symm.sum_comp, Fintype.sum_prod_type] at h00
    simpa only [Complex.re_sum, Matrix.conjTranspose_apply, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re, twoByTwoBlockSplitEquiv, Equiv.symm_symm, Fin.consEquiv_apply,
      Complex.star_def, mul_comm] using h00
  have hω_le (v : TorusVertex w h) : (∑ r : Fin 3 → Fin d, ‖ω v r‖ ^ 2) ≤ 1 := by
    rw [← hcol_norm v]
    exact Finset.single_le_sum (f := fun s : Fin d ↦ ∑ r : Fin 3 → Fin d,
      ‖U v (Fin.cons s r) 0‖ ^ 2) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ (0 : Fin d))
  have hω_prod_one : (∏ v : TorusVertex w h, ∑ r : Fin 3 → Fin d, ‖ω v r‖ ^ 2) = 1 := by
    have hsq : ‖Ω‖ ^ 2 = 1 := by rw [hΩ_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    calc (∏ v : TorusVertex w h, ∑ r : Fin 3 → Fin d, ‖ω v r‖ ^ 2) =
          ∑ rA : TorusVertex w h → Fin 3 → Fin d, ∏ v : TorusVertex w h, ‖ω v (rA v)‖ ^ 2 :=
        Fintype.prod_sum _
      _ = ∑ rA : TorusVertex w h → Fin 3 → Fin d, ‖Ω.ofLp rA‖ ^ 2 :=
        Finset.sum_congr rfl fun rA _ ↦ by rw [hΩ_prod, norm_prod, Finset.prod_pow]
      _ = 1 := hsq
  have hω_one (v : TorusVertex w h) : (∑ r : Fin 3 → Fin d, ‖ω v r‖ ^ 2) = 1 := by
    by_contra hne
    have hlt : (∑ r : Fin 3 → Fin d, ‖ω v r‖ ^ 2) < 1 := lt_of_le_of_ne (hω_le v) hne
    have hrest (s : Finset (TorusVertex w h)) :
        (∏ u ∈ s, ∑ r : Fin 3 → Fin d, ‖ω u r‖ ^ 2) ≤ 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact (mul_le_mul_of_nonneg_right (hω_le a)
          (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
          (by simpa only [one_mul] using ih)
    have hprod_lt : (∏ u : TorusVertex w h, ∑ r : Fin 3 → Fin d, ‖ω u r‖ ^ 2) < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (hrest _)) hlt
    linarith only [hω_prod_one, hprod_lt]
  have hU_zero (v : TorusVertex w h) (α : Fin 4 → Fin d) :
      U v α 0 = (if α 0 = 0 then 1 else 0) * ω v (Fin.tail α) := by
    have hα : α = Fin.cons (α 0) (Fin.tail α) := (Fin.cons_self_tail α).symm
    by_cases h0 : α 0 = 0
    · simp only [h0, ↓reduceIte, one_mul, ω]; rw [← h0, ← hα]
    · simp only [h0, ↓reduceIte, zero_mul]
      have hsum0 : (∑ s ∈ Finset.univ.erase (0 : Fin d), ∑ r : Fin 3 → Fin d,
          ‖U v (Fin.cons s r) 0‖ ^ 2) = 0 := by
        have hcn := hcol_norm v
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))] at hcn
        change (∑ r : Fin 3 → Fin d, ‖ω v r‖ ^ 2) + _ = 1 at hcn; linarith only [hcn, hω_one v]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)).mp hsum0 (α 0) (Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h1 (Fin.tail α)
        (Finset.mem_univ _)
      rw [hα]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  let φ (v : TorusVertex w h) (s : Fin d) : (Fin 4 → Fin d) → ℂ :=
    (U v)ᴴ *ᵥ fun α ↦ (if α 0 = s then 1 else 0) * ω v (Fin.tail α)
  have hφ_zero (v : TorusVertex w h) : φ v 0 = Pi.single (0 : Fin 4 → Fin d) 1 := by
    have hcol : U v *ᵥ Pi.single (0 : Fin 4 → Fin d) 1 =
        fun α ↦ (if α 0 = 0 then 1 else 0) * ω v (Fin.tail α) :=
      funext fun α ↦ by rw [Matrix.mulVec_single_one]; exact hU_zero v α
    dsimp only [φ]; rw [← hcol, Matrix.mulVec_mulVec, hU_mul v, Matrix.one_mulVec]
  have hφ_ne_zero (v : TorusVertex w h) (s : Fin d) : ∃ τ : Fin 4 → Fin d, φ v s τ ≠ 0 := by
    by_contra hall; push Not at hall
    have hUr : U v * (U v)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp
          (Uloc v).property
    have h0 :
        (fun α : Fin 4 → Fin d ↦ (if α 0 = s then (1 : ℂ) else 0) * ω v (Fin.tail α)) = 0 := by
      rw [← Matrix.one_mulVec (fun α ↦ _), ← hUr, ← Matrix.mulVec_mulVec]
      change U v *ᵥ φ v s = 0; rw [show φ v s = 0 from funext hall, Matrix.mulVec_zero]
    have hω0 (r : Fin 3 → Fin d) : ω v r = 0 := by simpa using congrFun h0 (Fin.cons s r)
    have := hω_one v; simp [hω0] at this
  have henergy_match (σc : TorusVertex w h → Fin d) (η : TorusVertex (w * 2) (h * 2) → Fin d)
      (hne : (∏ v : TorusVertex w h, φ v (σc v) (fun i ↦ η (tile (v, i)))) ≠ 0) :
      plaquetteEnergy (w * 2) (h * 2) η = plaquetteEnergy w h σc := by
    let vψ := (physicalStateProduct (EuclideanSpace.basisFun _ ℂ σc) Ω).ofLp
    have hMdag : (Mᴴ *ᵥ vψ) η = ∏ v : TorusVertex w h, φ v (σc v) (fun i ↦ η (tile (v, i))) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        vψ, physicalStateProduct, EuclideanSpace.basisFun_apply, M,
        twoByTwoDepthOneRenormMatrix_apply, hΩ_prod]
      rw [Finset.sum_eq_single σc (fun σ' _ hσ' ↦ by simp [hσ']) (by simp)]
      have h1 : (EuclideanSpace.single σc (1 : ℂ)).ofLp σc = 1 := by simp
      simp only [h1, one_mul, star_prod, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun v (r : Fin 3 → Fin d) ↦
        star (U v (Fin.cons (σc v) r) (fun i ↦ η (tile (v, i)))) * ω v r)]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp only [φ, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      rw [← (twoByTwoBlockSplitEquiv (Fin d)).symm.sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single (σc v) (fun s' _ hs' ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [twoByTwoBlockSplitEquiv, hs']) (by simp)]
      simp [twoByTwoBlockSplitEquiv]
    have h1 : (M * Hf * Mᴴ) *ᵥ vψ = (plaquetteEnergy w h σc : ℂ) • vψ := by
      rw [heq, hHc_diag]; exact tensorSum_diagonal_eigenvector _ hHancΩ σc
    have h2 := congrArg (Mᴴ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc Mᴴ, ← Matrix.mul_assoc Mᴴ, hM.1,
      Matrix.one_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h2
    have hη := congrFun h2 η
    rw [hHf_diag, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hMdag] at hη
    exact Nat.cast_injective (mul_right_cancel₀ hne hη)
  exact false_of_plaquetteEnergy_eq_of_prod_ne_zero hd φ hφ_zero hφ_ne_zero henergy_match

end UniversalDepthOneNoGo

end TNLean.PEPS
