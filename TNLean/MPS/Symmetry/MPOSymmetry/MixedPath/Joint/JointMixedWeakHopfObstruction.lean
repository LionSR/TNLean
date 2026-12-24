/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PreBialgebraDual.PreBialgebraDualWeakHopfAxioms
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfRealization
import Mathlib.RingTheory.PiTensorProduct

/-!
# Cross-sector trace constraint and uniqueness of the weak-Hopf antipode

* `JointMixedFusionData.mul_D₀_D₁_eq_of_dualGauge`: the cross-sector trace identity
  `D.M a y x * D₀ x * D₁ x = D.M (D.dual a) x y * D₀ y * D₁ y`, which every multi-block fusion
  datum with unit block weights satisfies. It fails for the regular module of `Rep(S₃)`, so that
  module admits no such datum and needs nontrivial block weights.
* `MPOTensor.PreBialgebraDual.antipode_unique`: uniqueness of the weak-Hopf antipode
  (Böhm--Nill--Szlachányi Prop. 2.10).

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B.
* Molnár et al., arXiv:2204.05940v1, Sections 4 and 6.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker TensorProduct ComplexOrder

noncomputable section

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

namespace JointMixedFusionData
variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} (D : JointMixedFusionData r s d₀ d₁ D₀ D₁)

private def crossSectorTrace {χ : ℕ}
    (T : MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) χ) (x y : Fin s) : ℂ :=
  let e := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)
  ∑ p : Fin (D₀ y) × Fin (D₁ y), ∑ q : Fin (D₀ x) × Fin (D₁ x),
    (T (e (.inr (.inl ⟨y, p.1, p.2⟩)), e (.inr (.inl ⟨x, q.1, q.2⟩))) *
      T (e (.inr (.inr (.inl ⟨y, p.2, p.1⟩))), e (.inr (.inr (.inl ⟨x, q.2, q.1⟩))))).trace

private theorem crossSectorTrace_physicalAdjoint {χ : ℕ}
    (T : MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) χ) (x y : Fin s) :
    crossSectorTrace (MPOTensor.physicalAdjointTensor T) x y = star (crossSectorTrace T y x) := by
  have htr (A B : Matrix (Fin χ) (Fin χ) ℂ) :
      (A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ)).trace = star (A * B).trace := by
    rw [← Matrix.map_mul, Matrix.trace, Matrix.trace, star_sum]; rfl
  simp only [crossSectorTrace, star_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ htr _ _

private theorem crossSectorTrace_conj {χ₁ χ₂ : ℕ}
    {T₁ : MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) χ₁}
    {T₂ : MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) χ₂}
    {G : Matrix (Fin χ₁) (Fin χ₂) ℂ} {H : Matrix (Fin χ₂) (Fin χ₁) ℂ}
    (hHG : H * G = 1) (hConj : ∀ i j, T₁ (i, j) = G * T₂ (i, j) * H) (x y : Fin s) :
    crossSectorTrace T₁ x y = crossSectorTrace T₂ x y := by
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hConj, hConj]; generalize T₂ _ = A; generalize T₂ _ = B
  calc (G * A * H * (G * B * H)).trace
      = (G * (A * ((H * G) * B)) * H).trace := by simp only [Matrix.mul_assoc]
    _ = (A * B).trace := by
        rw [hHG, Matrix.one_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hHG, Matrix.one_mul]

private theorem crossSectorTrace_jointMPO (hw1 : D.w = fun _ ↦ 1) (a : Fin r) (x y : Fin s) :
    crossSectorTrace (D.jointMPO a) x y = ((D.M a x y * D₀ y * D₁ y : ℕ) : ℂ) := by
  have htr_sub (M : Matrix (Fin (D.χ₀ a) ⊕ Fin (D.χ₁ a)) _ ℂ) :
      (M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm).trace = M.trace := by
    rw [Matrix.trace, ← finSumFinEquiv.sum_comp]
    simp [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  have hterm (p : Fin (D₀ y) × Fin (D₁ y)) (q : Fin (D₀ x) × Fin (D₁ x)) :
      let e := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)
      (D.jointMPO a (e (.inr (.inl ⟨y, p.1, p.2⟩)), e (.inr (.inl ⟨x, q.1, q.2⟩))) *
        D.jointMPO a (e (.inr (.inr (.inl ⟨y, p.2, p.1⟩))),
          e (.inr (.inr (.inl ⟨x, q.2, q.1⟩))))).trace =
      ∑ μν : Fin (D.M a x y) × Fin (D.M a x y),
        (∑ α : Fin (D.χ₀ a), D.VA₀ a x y μν.2 p.1 (finProdFinEquiv (α, q.1)) *
          D.WA₀ a x y μν.1 (finProdFinEquiv (α, q.1)) p.1) *
        (∑ β : Fin (D.χ₁ a), D.VA₁ a x y μν.1 p.2 (finProdFinEquiv (β, q.2)) *
          D.WA₁ a x y μν.2 (finProdFinEquiv (β, q.2)) p.2) := by
    dsimp only; simp only [jointMPO, hw1, weightedJointMixedMPO_one, jointMixedMPO_equivFin]
    rw [Matrix.submatrix_mul_equiv, htr_sub]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type,
      jointMixedMPOLetter, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    trans ∑ αβ : Fin (D.χ₀ a) × Fin (D.χ₁ a),
        ∑ μν : Fin (D.M a x y) × Fin (D.M a x y),
          (D.VA₀ a x y μν.2 p.1 (finProdFinEquiv (αβ.1, q.1)) *
            D.WA₀ a x y μν.1 (finProdFinEquiv (αβ.1, q.1)) p.1) *
          (D.VA₁ a x y μν.1 p.2 (finProdFinEquiv (αβ.2, q.2)) *
            D.WA₁ a x y μν.2 (finProdFinEquiv (αβ.2, q.2)) p.2)
    · simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
  simp only [crossSectorTrace, hterm]; rw [← Fintype.sum_prod_type', Finset.sum_comm]
  have htrVW {χ : ℕ} {D' : Fin s → ℕ} (V : Matrix (Fin (D' y)) (Fin (χ * D' x)) ℂ)
      (W : Matrix (Fin (χ * D' x)) (Fin (D' y)) ℂ) :
      (V * W).trace = ∑ p : Fin (D' y) × Fin (D' x), ∑ α : Fin χ,
        V p.1 (finProdFinEquiv (α, p.2)) * W (finProdFinEquiv (α, p.2)) p.1 := by
    rw [Matrix.trace, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Matrix.diag, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
  have htrμν (μν : Fin (D.M a x y) × Fin (D.M a x y)) :
      (∑ pq : (Fin (D₀ y) × Fin (D₁ y)) × (Fin (D₀ x) × Fin (D₁ x)),
        (∑ α, D.VA₀ a x y μν.2 pq.1.1 (finProdFinEquiv (α, pq.2.1)) *
          D.WA₀ a x y μν.1 (finProdFinEquiv (α, pq.2.1)) pq.1.1) *
        (∑ β, D.VA₁ a x y μν.1 pq.1.2 (finProdFinEquiv (β, pq.2.2)) *
          D.WA₁ a x y μν.2 (finProdFinEquiv (β, pq.2.2)) pq.1.2)) =
      (D.VA₀ a x y μν.2 * D.WA₀ a x y μν.1).trace *
        (D.VA₁ a x y μν.1 * D.WA₁ a x y μν.2).trace := by
    rw [htrVW, htrVW, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.prodProdProdComm _ _ _ _) _ _ fun _ ↦ rfl
  simp_rw [htrμν, Fintype.sum_prod_type]
  have hdiag (μ ν : Fin (D.M a x y)) :
      (D.VA₀ a x y ν * D.WA₀ a x y μ).trace * (D.VA₁ a x y μ * D.WA₁ a x y ν).trace =
        if μ = ν then (D₀ y : ℂ) * (D₁ y : ℂ) else 0 := by
    by_cases h : μ = ν
    · subst h; rw [(D.hA₀ a x).retract ⟨y, μ⟩, (D.hA₁ a x).retract ⟨y, μ⟩]
      simp [Matrix.trace]
    · rw [(D.hA₁ a x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ (by simpa using h)]; simp [h]
  simp [hdiag, mul_assoc]

/-- **Unconditional cross-sector trace constraint from `D.dualGauge`:**
using only biorthogonality (`D.hA₀`, `D.hA₁`) and gauge invariance of the cross-sector trace
`Φ(T, x, y) = ∑_{r,s,k,l} Tr(T(01(y,r,s), 01(x,k,l)) T(10(y,s,r), 10(x,l,k)))`, any unweighted
`JointMixedFusionData` obeys `D.M a y x * D₀ x * D₁ x = D.M (D.dual a) x y * D₀ y * D₁ y`.
Source: GLM23, Section 5. -/
theorem mul_D₀_D₁_eq_of_dualGauge (hw1 : D.w = fun _ ↦ 1) (a : Fin r) (x y : Fin s) :
    D.M a y x * D₀ x * D₁ x = D.M (D.dual a) x y * D₀ y * D₁ y := by
  let g := D.dualGauge a
  have hHG : mixedEndpointBondGauge g.H₀ g.H₁ g.c⁻¹ *
      mixedEndpointBondGauge g.G₀ g.G₁ g.c = 1 := by
    simpa only [inv_inv] using mixedEndpointBondGauge_mul g.H₀ g.H₁ g.G₀ g.G₁
      (inv_ne_zero g.hc) g.hHG₀ g.hHG₁
  have h := crossSectorTrace_conj hHG
    (physicalAdjointTensor_weightedJointMixedMPO_of_gauge D.toJointMixedFusionBase D.hw a g) x y
  change crossSectorTrace (MPOTensor.physicalAdjointTensor (D.jointMPO a)) x y =
    crossSectorTrace (D.jointMPO (D.dual a)) x y at h
  rw [crossSectorTrace_physicalAdjoint, D.crossSectorTrace_jointMPO hw1 a y x,
    D.crossSectorTrace_jointMPO hw1 (D.dual a) x y] at h
  exact Nat.cast_injective (R := ℂ) (by simpa using h)

end JointMixedFusionData
end MPSTensor.MPOSymmetry

namespace MPOTensor.PreBialgebraDual

section AntipodeUniqueness
variable {B : Type*} [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B] [FiniteDimensional ℂ B]
variable (σ : PreBialgebraBoundaryStar B)

private def endConv (F G : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ) :
    PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ :=
  LinearMap.mul' ℂ _ ∘ₗ TensorProduct.map F G ∘ₗ Coalgebra.comul (R := ℂ)

private theorem mul₃_eq_endConv_left {F G H : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ}
    (f : PreBialgebraDual σ) :
    mul₃ _ (TensorProduct.map (TensorProduct.map F G) H (comul₂ _ f)) =
      endConv σ (endConv σ F G) H f := by
  change mul₃ _ (TensorProduct.map (TensorProduct.map F G) H
      ((Coalgebra.comul (R := ℂ)).rTensor _ (Coalgebra.comul (R := ℂ) f))) =
    LinearMap.mul' ℂ _ (TensorProduct.map (endConv σ F G) H (Coalgebra.comul (R := ℂ) f))
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply, endConv,
      LinearMap.comp_apply]
    induction Coalgebra.comul (R := ℂ) a using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, add_mul, h₁, h₂]
    | tmul u v => simp

private theorem mul₃_eq_endConv_right
    {F G H : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ} (f : PreBialgebraDual σ) :
    mul₃ _ (TensorProduct.map (TensorProduct.map F G) H (comul₂ _ f)) =
      endConv σ F (endConv σ G H) f := by
  let μ := LinearMap.mul' ℂ (PreBialgebraDual σ)
  have hassoc (t : (PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) ⊗[ℂ] _) :
      mul₃ _ (TensorProduct.map (TensorProduct.map F G) H t) =
        μ (TensorProduct.map F (μ ∘ₗ TensorProduct.map G H)
          (TensorProduct.assoc ℂ _ _ _ t)) := by
    induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul p c =>
      induction p using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | tmul a b => simp [μ, mul_assoc]
  rw [hassoc, show TensorProduct.assoc ℂ _ _ _ (comul₂ (PreBialgebraDual σ) f) =
      (Coalgebra.comul (R := ℂ)).lTensor _ (Coalgebra.comul (R := ℂ) f) from
    LinearMap.congr_fun (Coalgebra.coassoc (R := ℂ) (A := PreBialgebraDual σ)) f]
  change μ (TensorProduct.map F (μ ∘ₗ TensorProduct.map G H)
      ((Coalgebra.comul (R := ℂ)).lTensor _ (Coalgebra.comul (R := ℂ) f))) =
    μ (TensorProduct.map F (endConv σ G H) (Coalgebra.comul (R := ℂ) f))
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply, endConv,
      LinearMap.comp_apply, μ]

/-- **Uniqueness of the weak-Hopf antipode (Böhm--Nill--Szlachányi Prop. 2.10):**
any two `ℂ`-linear maps `S, S'` satisfying the three weak-Hopf antipode axioms on
`PreBialgebraDual σ` coincide via `S = S * ε_t = S * (id * S') = ε_s * S' = S'`.
Source: Böhm--Nill--Szlachányi, J. Algebra 221 (1999), Proposition 2.10. -/
theorem antipode_unique {S S' : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ}
    (hS₁ : ∀ f, LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id S (Coalgebra.comul f)) =
      targetCounitMap _ f)
    (hS₂ : ∀ f, LinearMap.mul' ℂ _ (TensorProduct.map S LinearMap.id (Coalgebra.comul f)) =
      sourceCounitMap _ f)
    (hS₃ : ∀ f,
      mul₃ _ (TensorProduct.map (TensorProduct.map S LinearMap.id) S (comul₂ _ f)) = S f)
    (hS'₁ : ∀ f, LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id S' (Coalgebra.comul f)) =
      targetCounitMap _ f)
    (hS'₂ : ∀ f, LinearMap.mul' ℂ _ (TensorProduct.map S' LinearMap.id (Coalgebra.comul f)) =
      sourceCounitMap _ f)
    (hS'₃ : ∀ f,
      mul₃ _ (TensorProduct.map (TensorProduct.map S' LinearMap.id) S' (comul₂ _ f)) = S' f) :
    S = S' := by
  have h1 : endConv σ S (endConv σ LinearMap.id S) = S :=
    LinearMap.ext fun f ↦ (mul₃_eq_endConv_right σ f).symm.trans (hS₃ f)
  have h2 : endConv σ (endConv σ S' LinearMap.id) S' = S' :=
    LinearMap.ext fun f ↦ (mul₃_eq_endConv_left σ f).symm.trans (hS'₃ f)
  have h3 : endConv σ LinearMap.id S = endConv σ LinearMap.id S' :=
    LinearMap.ext fun f ↦ (hS₁ f).trans (hS'₁ f).symm
  have h4 : endConv σ S LinearMap.id = endConv σ S' LinearMap.id :=
    LinearMap.ext fun f ↦ (hS₂ f).trans (hS'₂ f).symm
  calc S = endConv σ S (endConv σ LinearMap.id S) := h1.symm
    _ = endConv σ S (endConv σ LinearMap.id S') := by rw [h3]
    _ = endConv σ (endConv σ S LinearMap.id) S' := LinearMap.ext fun f ↦
        (mul₃_eq_endConv_right σ f).symm.trans (mul₃_eq_endConv_left σ f)
    _ = endConv σ (endConv σ S' LinearMap.id) S' := by rw [h4]
    _ = S' := h2

end AntipodeUniqueness
end MPOTensor.PreBialgebraDual
