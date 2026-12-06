/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfOneSite

/-!
# Multiplicity-sum trace obstructions for the unweighted antipode on multi-block weak Hopf data

Establishes sharp necessary multiplicity-sum constraints forced by the Böhm--Nill--Szlachányi
(BNS) first and second antipode axioms for the unweighted conjugate-transpose candidate
`S(X) = (σ X)ᴴ` on `JointMixedFusionData`:

* `JointMixedFusionData.sum_M_eq_bondDim_of_isJointWordRowIsometry`: whenever `D.O₁ a` is one-site
  row-isometric and `D.VA₀ a = (D.WA₀ a)ᴴ`, `D.VA₁ a = (D.WA₁ a)ᴴ`, blocked-word sector
  row-isometry forces `∀ y, ∑ x, D.M a x y = D.χ₀ a`.
* `JointMixedFusionData.sum_M_mul_D₁_eq_of_isJointWordColIsometry`: whenever `D.O₀ a` is one-site
  column-isometric and `D.VA₀ a = (D.WA₀ a)ᴴ`, `D.VA₁ a = (D.WA₁ a)ᴴ`, blocked-word sector
  column-isometry forces transition preservation `0 < D.M a x y → D₀ y = D₀ x` and the weighted
  identity `∀ x, ∑ y, D.M a x y * D₁ y = D.χ₁ a * D₁ x`.
* `JointMixedFusionData.sum_M_eq_bondDim_of_isJointWordColIsometry`: assuming both `D.O₀ a` and
  `D.O₁ a` are one-site column-isometric, blocked-word sector column-isometry forces
  `∀ x, ∑ y, D.M a x y = D.χ₁ a`.
* `JointMixedFusionData.not_isBNSWeakHopfData_of_sum_M_col_ne_bondDim` and
  `JointMixedFusionData.not_isBNSWeakHopfData_of_sum_M_row_ne_bondDim`: sharp obstructions ruling
  out the unweighted antipode `S(X) = (σ X)ᴴ` on non-invertible unequal-dimension module
  categories (such as `Rep(S₃)` on its regular module `s = 3`, where
  `∑ x, M(σ, x, 0) = 1 ≠ 2 = χ(σ)`).

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B.
* Molnár et al., arXiv:2204.05940v1, Sections 4 and 6.
-/

set_option maxSynthPendingDepth 3

open scoped Matrix BigOperators Kronecker TensorProduct ComplexOrder

noncomputable section

namespace MPSTensor.MPOSymmetry

namespace JointMixedFusionData
variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} (D : JointMixedFusionData r s d₀ d₁ D₀ D₁)

private def finSuccFunEquiv (α : Type*) (m : ℕ) : α × (Fin m → α) ≃ (Fin (m + 1) → α) where
  toFun p := Fin.cases p.1 p.2
  invFun w := (w 0, w ∘ Fin.succ)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)

private theorem blockOp_eq_of_eq {d χ L₁ L₂ : ℕ} (h : L₁ = L₂) (T : MPOTensor d χ)
    (u v : Fin L₂ → Fin d) :
    T.blockOp L₁ (u ∘ finCongr h, v ∘ finCongr h) = T.blockOp L₂ (u, v) := by
  subst h; rfl

private theorem pos_of_wordTupleSpanTop_one {d : ℕ} {D' : Fin s → ℕ}
    {A : ∀ x : Fin s, MPSTensor d (D' x)} (hSpan : MPSTensor.WordTupleSpanTop A 1)
    (x : Fin s) (hDx : 0 < D' x) : 0 < d := by
  by_contra hd; have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd; subst hd0
  have htop := (MPSTensor.wordTupleSpanTop_one_iff A).mp hSpan
  have hempty : Set.range (fun i : Fin 0 ↦ fun z ↦ A z i) = ∅ := Set.range_eq_empty _
  rw [hempty, Submodule.span_empty] at htop
  have hmem : Pi.single x (1 : Matrix (Fin (D' x)) (Fin (D' x)) ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (htop.symm ▸ Submodule.mem_top)
  simpa using congrFun (congrFun (congrFun hmem x) ⟨0, hDx⟩) ⟨0, hDx⟩

private theorem mixedSectorProj_trace (b : Bool) (a : Fin r) :
    (mixedSectorProj D.χ₀ D.χ₁ b a).trace = if b then (D.χ₁ a : ℂ) else (D.χ₀ a : ℂ) := by
  rw [Matrix.trace, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  cases b <;> simp [mixedSectorProj, Matrix.diag, Matrix.submatrix_apply]

private theorem submatrix_mul_conjTranspose_submatrix {m n : ℕ}
    (A B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
    A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      (B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ =
      (A * Bᴴ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

private theorem conjTranspose_submatrix_mul_submatrix {m n : ℕ}
    (A B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
    (A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ *
      B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      (Aᴴ * B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

private theorem row_tail_11_reduce (a : Fin r) (i₁ : Fin d₁)
    (hO₁ : ∑ k, D.O₁ a (i₁, k) * (D.O₁ a (i₁, k))ᴴ = 1) :
    let p₁₁ := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁) (.inr (.inr (.inr i₁)))
    ∀ (m : ℕ) (p₀ : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)),
      jointPhysRightSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm p₀) = true →
      ∑ w, (D.jointMPO a).blockOp (m + 1) (Fin.cases p₀ (fun _ : Fin m ↦ p₁₁), w) *
        ((D.jointMPO a).blockOp (m + 1) (Fin.cases p₀ (fun _ : Fin m ↦ p₁₁), w))ᴴ =
      ∑ w₀, D.jointMPO a (p₀, w₀) * (D.jointMPO a (p₀, w₀))ᴴ := by
  intro p₁₁
  have h11 : ∑ w₀, D.jointMPO a (p₁₁, w₀) * (D.jointMPO a (p₁₁, w₀))ᴴ =
      mixedSectorProj D.χ₀ D.χ₁ true a := by
    rw [← (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).sum_comp]
    simp only [jointMPO, p₁₁, jointMixedMPO_equivFin, submatrix_mul_conjTranspose_submatrix]
    ext α β; obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
    obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
    rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.conjTranspose_apply, mixedSectorProj, ↓reduceIte]
    rcases α with α | α <;> rcases β with β | β <;>
      simp only [jointMixedMPOLetter, zero_mul, mul_zero, star_zero, Finset.sum_const_zero,
        add_zero, zero_add, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      using congrFun (congrFun hO₁ α) β
  intro m; induction m with
  | zero =>
    intro p₀ _
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun w ↦ by simp
  | succ m ih =>
    intro p₀ hp₀
    have hsplit : (∑ w, (D.jointMPO a).blockOp (m + 2)
          (Fin.cases p₀ (fun _ : Fin (m + 1) ↦ p₁₁), w) *
          ((D.jointMPO a).blockOp (m + 2) (Fin.cases p₀ (fun _ : Fin (m + 1) ↦ p₁₁), w))ᴴ) =
        ∑ w₀, D.jointMPO a (p₀, w₀) *
          (∑ w', (D.jointMPO a).blockOp (m + 1) (Fin.cases p₁₁ (fun _ : Fin m ↦ p₁₁), w') *
            ((D.jointMPO a).blockOp (m + 1) (Fin.cases p₁₁ (fun _ : Fin m ↦ p₁₁), w'))ᴴ) *
          (D.jointMPO a (p₀, w₀))ᴴ := by
      rw [← (finSuccFunEquiv _ (m + 1)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      change (D.jointMPO a).blockOp (m + 2) (_, Fin.cases w₀ w') *
          ((D.jointMPO a).blockOp (m + 2) (_, Fin.cases w₀ w'))ᴴ = _
      rw [MPTensor.blockOp_succ_apply (D.jointMPO a) (m + 1) _ (Fin.cases w₀ w'),
        Fin.cases_zero, Fin.cases_zero,
        show Fin.cases p₀ (fun _ : Fin (m + 1) ↦ p₁₁) ∘ Fin.succ =
          Fin.cases p₁₁ (fun _ : Fin m ↦ p₁₁) from funext (Fin.cases rfl fun _ ↦ rfl),
        show Fin.cases w₀ w' ∘ Fin.succ = w' from funext fun _ ↦ rfl, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hsplit, ih p₁₁ (by simp [p₁₁, jointPhysRightSide]), h11]
    refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
    dsimp only [jointMPO]; rw [jointMixedMPO_mul_mixedSectorProj, ite_eq_left hp₀]

/-- **Multiplicity-sum trace constraint from blocked-word sector row-isometry:**
whenever `D.O₁ a` is one-site row-isometric and `D.VA₀ a = (D.WA₀ a)ᴴ`, `D.VA₁ a = (D.WA₁ a)ᴴ`,
`IsJointWordRowIsometry` at `D.spanLength` forces `∀ y, ∑ x, D.M a x y = D.χ₀ a`.
Source: Böhm--Nill--Szlachányi Def. 2.1; GLM23, Section 5 and Appendix B. -/
theorem sum_M_eq_bondDim_of_isJointWordRowIsometry
    (hRow : IsJointWordRowIsometry D.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      (fun a ↦ (D.jointMPO a).blockOp D.spanLength))
    (a : Fin r) (hO₁ : ∀ i j, ∑ k, D.O₁ a (i, k) * (D.O₁ a (j, k))ᴴ = if i = j then 1 else 0)
    (hIsoA₀ : ∀ x y μ, D.VA₀ a x y μ = (D.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ x y μ, D.VA₁ a x y μ = (D.WA₁ a x y μ)ᴴ)
    (y : Fin s) : ∑ x : Fin s, D.M a x y = D.χ₀ a := by
  obtain ⟨x₀, _, _⟩ := D.hM_pos D.unit
  have hd₁ := pos_of_wordTupleSpanTop_one D.hSpan₁ x₀ (D.hD₁ x₀)
  let i₁ : Fin d₁ := ⟨0, hd₁⟩
  let p₁₁ := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁) (.inr (.inr (.inr i₁)))
  let r' : Fin (D₀ y) := ⟨0, D.hD₀ y⟩
  let s' : Fin (D₁ y) := ⟨0, D.hD₁ y⟩
  let p₀₁ := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁) (.inr (.inl ⟨y, r', s'⟩))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero D.spanLength_pos.ne'
  have hOne : ∑ w₀, D.jointMPO a (p₀₁, w₀) * (D.jointMPO a (p₀₁, w₀))ᴴ =
      mixedSectorProj D.χ₀ D.χ₁ false a := by
    let u : Fin (m + 1) → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁) :=
      Fin.cases p₀₁ (fun _ : Fin m ↦ p₁₁)
    have hcomp : IsJointChainCompatible d₀ d₁ D₀ D₁ u := by
      intro ⟨t, ht⟩; cases t with
      | zero => simp [u, p₀₁, p₁₁, jointPhysRightSide, jointPhysLeftSide]
      | succ t => simp [u, p₁₁, jointPhysRightSide, jointPhysLeftSide]
    have hR := hRow a (u ∘ finCongr hm) (u ∘ finCongr hm)
    have hcomp' : IsJointChainCompatible d₀ d₁ D₀ D₁ (u ∘ finCongr hm) := fun ⟨t, ht⟩ ↦
      hcomp ⟨t, by omega⟩
    rw [ite_eq_left ⟨rfl, hcomp'⟩] at hR
    have h0side : jointPhysLeftSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm
        ((u ∘ finCongr hm) ⟨0, D.spanLength_pos⟩)) = false := by
      simp [u, p₀₁, jointPhysLeftSide]
    rw [h0side] at hR
    have hbl : ∑ w, (D.jointMPO a).blockOp D.spanLength (u ∘ finCongr hm, w) *
        ((D.jointMPO a).blockOp D.spanLength (u ∘ finCongr hm, w))ᴴ =
        ∑ w, (D.jointMPO a).blockOp (m + 1) (u, w) * ((D.jointMPO a).blockOp (m + 1) (u, w))ᴴ :=
      Fintype.sum_equiv (Equiv.arrowCongr (finCongr hm) (Equiv.refl _)) _ _ fun w ↦ by
        set w' := (finCongr hm).arrowCongr (Equiv.refl _) w
        have hw : w = w' ∘ finCongr hm := funext fun t ↦ by simp [w', Equiv.arrowCongr]
        conv_lhs => rw [hw]
        rw [blockOp_eq_of_eq hm]
    rw [hbl, D.row_tail_11_reduce a i₁ (by simpa using hO₁ i₁ i₁) m p₀₁
      (by simp [p₀₁, jointPhysRightSide])] at hR
    exact hR
  have hWA₁ (x y') (μ : Fin (D.M a x y')) : D.WA₁ a x y' μ = (D.VA₁ a x y' μ)ᴴ := by
    rw [hIsoA₁, Matrix.conjTranspose_conjTranspose]
  have htr := congrArg Matrix.trace hOne
  rw [D.mixedSectorProj_trace false a] at htr
  simp only [Bool.false_eq_true, ↓reduceIte] at htr
  have hLHS : (∑ w₀, D.jointMPO a (p₀₁, w₀) * (D.jointMPO a (p₀₁, w₀))ᴴ).trace =
      ((∑ x : Fin s, D.M a x y : ℕ) : ℂ) := by
    rw [← (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).sum_comp, Matrix.trace_sum]
    simp only [jointMPO, p₀₁, jointMixedMPO_equivFin, submatrix_mul_conjTranspose_submatrix]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have htr_sub (M : Matrix (Fin (D.χ₀ a) ⊕ Fin (D.χ₁ a)) (Fin (D.χ₀ a) ⊕ Fin (D.χ₁ a)) ℂ) :
        (M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm).trace = M.trace := by
      rw [Matrix.trace, ← finSumFinEquiv.sum_comp]
      simp [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    simp_rw [htr_sub, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.conjTranspose_apply]
    simp only [jointMixedMPOLetter, mul_zero, star_zero, Finset.sum_const_zero,
      add_zero, zero_add, Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hinner : (∑ k : Fin (D₀ x), ∑ l : Fin (D₁ x), ∑ α : Fin (D.χ₀ a), ∑ γ : Fin (D.χ₁ a),
        (∑ μ : Fin (D.M a x y), D.WA₀ a x y μ (finProdFinEquiv (α, k)) r' *
          D.VA₁ a x y μ s' (finProdFinEquiv (γ, l))) *
        star (∑ ν : Fin (D.M a x y), D.WA₀ a x y ν (finProdFinEquiv (α, k)) r' *
          D.VA₁ a x y ν s' (finProdFinEquiv (γ, l)))) =
        ∑ μ : Fin (D.M a x y), ∑ ν : Fin (D.M a x y),
          (D.VA₀ a x y ν * D.WA₀ a x y μ) r' r' * (D.VA₁ a x y μ * D.WA₁ a x y ν) s' s' := by
      have hfac (μ ν : Fin (D.M a x y)) :
          (D.VA₀ a x y ν * D.WA₀ a x y μ) r' r' * (D.VA₁ a x y μ * D.WA₁ a x y ν) s' s' =
          ∑ k : Fin (D₀ x), ∑ l : Fin (D₁ x), ∑ α : Fin (D.χ₀ a), ∑ γ : Fin (D.χ₁ a),
            D.WA₀ a x y μ (finProdFinEquiv (α, k)) r' *
              D.VA₁ a x y μ s' (finProdFinEquiv (γ, l)) *
            star (D.WA₀ a x y ν (finProdFinEquiv (α, k)) r' *
              D.VA₁ a x y ν s' (finProdFinEquiv (γ, l))) := by
        have h0 : (D.VA₀ a x y ν * D.WA₀ a x y μ) r' r' =
            ∑ k : Fin (D₀ x), ∑ α : Fin (D.χ₀ a),
              D.VA₀ a x y ν r' (finProdFinEquiv (α, k)) *
                D.WA₀ a x y μ (finProdFinEquiv (α, k)) r' := by
          rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        have h1 : (D.VA₁ a x y μ * D.WA₁ a x y ν) s' s' =
            ∑ l : Fin (D₁ x), ∑ γ : Fin (D.χ₁ a),
              D.VA₁ a x y μ s' (finProdFinEquiv (γ, l)) *
                D.WA₁ a x y ν (finProdFinEquiv (γ, l)) s' := by
          rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        rw [h0, h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun α _ ↦
          Finset.sum_congr rfl fun γ _ ↦ ?_
        simp only [hIsoA₀, hWA₁, Matrix.conjTranspose_apply, star_mul']; ring
      simp_rw [hfac, star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [show (∑ k : Fin (D₀ x), ∑ l : Fin (D₁ x), ∑ α : Fin (D.χ₀ a), ∑ γ : Fin (D.χ₁ a),
          ∑ μ : Fin (D.M a x y), ∑ ν : Fin (D.M a x y),
            D.WA₀ a x y μ (finProdFinEquiv (α, k)) r' *
              D.VA₁ a x y μ s' (finProdFinEquiv (γ, l)) *
            star (D.WA₀ a x y ν (finProdFinEquiv (α, k)) r' *
              D.VA₁ a x y ν s' (finProdFinEquiv (γ, l)))) =
          ∑ p : (Fin (D₀ x) × Fin (D₁ x) × Fin (D.χ₀ a) × Fin (D.χ₁ a)),
            ∑ q : (Fin (D.M a x y) × Fin (D.M a x y)),
              D.WA₀ a x y q.1 (finProdFinEquiv (p.2.2.1, p.1)) r' *
                D.VA₁ a x y q.1 s' (finProdFinEquiv (p.2.2.2, p.2.1)) *
              star (D.WA₀ a x y q.2 (finProdFinEquiv (p.2.2.1, p.1)) r' *
                D.VA₁ a x y q.2 s' (finProdFinEquiv (p.2.2.2, p.2.1))) by
        simp only [Fintype.sum_prod_type]]
      rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
    rw [hinner]
    have hdiag (μ ν : Fin (D.M a x y)) :
        (D.VA₀ a x y ν * D.WA₀ a x y μ) r' r' * (D.VA₁ a x y μ * D.WA₁ a x y ν) s' s' =
          if μ = ν then 1 else 0 := by
      by_cases hμν : μ = ν
      · subst hμν; rw [(D.hA₀ a x).retract ⟨y, μ⟩, (D.hA₁ a x).retract ⟨y, μ⟩]; simp
      · rw [(D.hA₁ a x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ (by simpa using hμν)]; simp [hμν]
    simp [hdiag]
  rw [hLHS] at htr; exact Nat.cast_injective htr

private def prefixWord {α : Type*} (m : ℕ) (pDiag pLast : α) : Fin (m + 1) → α :=
  fun t ↦ if t.1 < m then pDiag else pLast

private theorem col_prefix_reduce (a : Fin r) (b : Bool)
    (pDiag : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
    (hL : jointPhysLeftSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm pDiag) = b)
    (hDiag : ∑ w₀, (D.jointMPO a (w₀, pDiag))ᴴ * D.jointMPO a (w₀, pDiag) =
      mixedSectorProj D.χ₀ D.χ₁ b a) :
    ∀ (m : ℕ) (p₁ p₂ : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)),
      jointPhysLeftSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm p₂) = b →
      ∑ w, ((D.jointMPO a).blockOp (m + 1) (w, prefixWord m pDiag p₁))ᴴ *
        (D.jointMPO a).blockOp (m + 1) (w, prefixWord m pDiag p₂) =
      ∑ w₀, (D.jointMPO a (w₀, p₁))ᴴ * D.jointMPO a (w₀, p₂) := by
  have hLeftBlock : ∀ (m : ℕ) (w v : Fin (m + 1) → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)),
      jointPhysLeftSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm (v 0)) = b →
      mixedSectorProj D.χ₀ D.χ₁ b a * (D.jointMPO a).blockOp (m + 1) (w, v) =
        (D.jointMPO a).blockOp (m + 1) (w, v) := by
    intro m w v hv
    cases m with
    | zero =>
      rw [MPTensor.blockOp_one]; dsimp only [jointMPO]
      rw [mixedSectorProj_mul_jointMixedMPO, ite_eq_left hv]
    | succ m =>
      rw [MPTensor.blockOp_succ_apply, ← Matrix.mul_assoc]; dsimp only [jointMPO]
      rw [mixedSectorProj_mul_jointMixedMPO, ite_eq_left hv]
  intro m; induction m with
  | zero =>
    intro p₁ p₂ _
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun w ↦ by simp [prefixWord]
  | succ m ih =>
    intro p₁ p₂ hp₂
    have hsplit : (∑ w, ((D.jointMPO a).blockOp (m + 2) (w, prefixWord (m + 1) pDiag p₁))ᴴ *
          (D.jointMPO a).blockOp (m + 2) (w, prefixWord (m + 1) pDiag p₂)) =
        ∑ w', ((D.jointMPO a).blockOp (m + 1) (w', prefixWord m pDiag p₁))ᴴ *
          ((∑ w₀, (D.jointMPO a (w₀, pDiag))ᴴ * D.jointMPO a (w₀, pDiag)) *
            (D.jointMPO a).blockOp (m + 1) (w', prefixWord m pDiag p₂)) := by
      rw [← (finSuccFunEquiv _ (m + 1)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
      change ((D.jointMPO a).blockOp (m + 2) (Fin.cases w₀ w', _))ᴴ *
          (D.jointMPO a).blockOp (m + 2) (Fin.cases w₀ w', _) = _
      rw [MPTensor.blockOp_succ_apply (D.jointMPO a) (m + 1) _ (prefixWord (m + 1) pDiag p₁),
        MPTensor.blockOp_succ_apply (D.jointMPO a) (m + 1) _ (prefixWord (m + 1) pDiag p₂),
        Fin.cases_zero, show Fin.cases w₀ w' ∘ Fin.succ = w' from funext fun _ ↦ rfl,
        show prefixWord (m + 1) pDiag p₁ 0 = pDiag by simp [prefixWord],
        show prefixWord (m + 1) pDiag p₂ 0 = pDiag by simp [prefixWord],
        show prefixWord (m + 1) pDiag p₁ ∘ Fin.succ = prefixWord m pDiag p₁ from
          funext fun t ↦ by simp [prefixWord],
        show prefixWord (m + 1) pDiag p₂ ∘ Fin.succ = prefixWord m pDiag p₂ from
          funext fun t ↦ by simp [prefixWord], Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hsplit, hDiag]
    have h0side : jointPhysLeftSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm
        (prefixWord m pDiag p₂ 0)) = b := by
      cases m with | zero => simpa [prefixWord] using hp₂ | succ m => simpa [prefixWord] using hL
    simp_rw [hLeftBlock m _ (prefixWord m pDiag p₂) h0side]
    exact ih p₁ p₂ hp₂

private theorem dim_and_weighted_sum_of_col_oneSite {χA χB : ℕ} {DA DB : Fin s → ℕ}
    {M : Fin s → Fin s → ℕ} (hDA : ∀ x, 0 < DA x) (hDB : ∀ x, 0 < DB x)
    (VA : ∀ x y, Fin (M x y) → Matrix (Fin (DA y)) (Fin (χA * DA x)) ℂ)
    (WA : ∀ x y, Fin (M x y) → Matrix (Fin (χA * DA x)) (Fin (DA y)) ℂ)
    (VB : ∀ x y, Fin (M x y) → Matrix (Fin (DB y)) (Fin (χB * DB x)) ℂ)
    (WB : ∀ x y, Fin (M x y) → Matrix (Fin (χB * DB x)) (Fin (DB y)) ℂ)
    (hIsoA : ∀ x y μ, VA x y μ = (WA x y μ)ᴴ) (hIsoB : ∀ x y μ, VB x y μ = (WB x y μ)ᴴ)
    (hRetA : ∀ x y μ, VA x y μ * WA x y μ = 1)
    (hOrthA : ∀ x y₁ y₂ (μ : Fin (M x y₁)) (ν : Fin (M x y₂)),
      (⟨y₁, μ⟩ : Σ y, Fin (M x y)) ≠ ⟨y₂, ν⟩ → VA x y₁ μ * WA x y₂ ν = 0)
    (hRetB : ∀ x y μ, VB x y μ * WB x y μ = 1)
    (hOrthB : ∀ x y₁ y₂ (μ : Fin (M x y₁)) (ν : Fin (M x y₂)),
      (⟨y₁, μ⟩ : Σ y, Fin (M x y)) ≠ ⟨y₂, ν⟩ → VB x y₁ μ * WB x y₂ ν = 0)
    (x : Fin s)
    (hOne : ∀ (k : Fin (DA x)) (l l' : Fin (DB x)) (α β : Fin χB),
      (∑ y : Fin s, ∑ r' : Fin (DA y), ∑ s' : Fin (DB y), ∑ γ : Fin χA,
        star (∑ μ : Fin (M x y), WA x y μ (finProdFinEquiv (γ, k)) r' *
          VB x y μ s' (finProdFinEquiv (α, l))) *
        (∑ ν : Fin (M x y), WA x y ν (finProdFinEquiv (γ, k)) r' *
          VB x y ν s' (finProdFinEquiv (β, l')))) =
      if l = l' ∧ α = β then 1 else 0) :
    (∀ y, 0 < M x y → DA y = DA x) ∧ (∑ y : Fin s, M x y * DB y = χB * DB x) := by
  have hWB (y) (μ : Fin (M x y)) : WB x y μ = (VB x y μ)ᴴ := by
    rw [hIsoB, Matrix.conjTranspose_conjTranspose]
  have hMat : ∑ y : Fin s, (DA y : ℂ) • ∑ μ : Fin (M x y), WB x y μ * VB x y μ =
      (DA x : ℂ) • (1 : Matrix (Fin (χB * DB x)) (Fin (χB * DB x)) ℂ) := by
    ext u v; obtain ⟨⟨α, l⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨β, l'⟩, rfl⟩ := finProdFinEquiv.surjective v
    have hsum := congrArg (fun f : Fin (DA x) → ℂ ↦ ∑ k, f k) (funext fun k ↦ hOne k l l' α β)
    have hRHS : (∑ _ : Fin (DA x), if l = l' ∧ α = β then (1 : ℂ) else 0) =
        ((DA x : ℂ) • (1 : Matrix (Fin (χB * DB x)) (Fin (χB * DB x)) ℂ))
          (finProdFinEquiv (α, l)) (finProdFinEquiv (β, l')) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Matrix.smul_apply, Matrix.one_apply, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq,
        smul_eq_mul]
      by_cases h1 : α = β <;> by_cases h2 : l = l' <;> simp [h1, h2]
    have hLHS : (∑ k : Fin (DA x), ∑ y : Fin s, ∑ r' : Fin (DA y), ∑ s' : Fin (DB y),
          ∑ γ : Fin χA, star (∑ μ : Fin (M x y), WA x y μ (finProdFinEquiv (γ, k)) r' *
            VB x y μ s' (finProdFinEquiv (α, l))) *
          (∑ ν : Fin (M x y), WA x y ν (finProdFinEquiv (γ, k)) r' *
            VB x y ν s' (finProdFinEquiv (β, l')))) =
        (∑ y : Fin s, (DA y : ℂ) • ∑ μ : Fin (M x y), WB x y μ * VB x y μ)
          (finProdFinEquiv (α, l)) (finProdFinEquiv (β, l')) := by
      rw [Finset.sum_comm, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have htrA (μ ν : Fin (M x y)) :
          (∑ k : Fin (DA x), ∑ γ : Fin χA, ∑ r' : Fin (DA y),
            star (WA x y μ (finProdFinEquiv (γ, k)) r') *
              WA x y ν (finProdFinEquiv (γ, k)) r') = if μ = ν then (DA y : ℂ) else 0 := by
        have h1 : (∑ k : Fin (DA x), ∑ γ : Fin χA, ∑ r' : Fin (DA y),
            star (WA x y μ (finProdFinEquiv (γ, k)) r') *
              WA x y ν (finProdFinEquiv (γ, k)) r') = (VA x y μ * WA x y ν).trace := by
          calc (∑ k : Fin (DA x), ∑ γ : Fin χA, ∑ r' : Fin (DA y),
                star (WA x y μ (finProdFinEquiv (γ, k)) r') *
                  WA x y ν (finProdFinEquiv (γ, k)) r')
              = ∑ p : Fin (DA x) × Fin χA, ∑ r' : Fin (DA y),
                  star (WA x y μ (finProdFinEquiv (p.2, p.1)) r') *
                    WA x y ν (finProdFinEquiv (p.2, p.1)) r' := by
                simp only [Fintype.sum_prod_type]
            _ = ∑ r' : Fin (DA y), ∑ p : Fin (DA x) × Fin χA, _ := Finset.sum_comm
            _ = (VA x y μ * WA x y ν).trace := by
                rw [Matrix.trace]; refine Finset.sum_congr rfl fun r' _ ↦ ?_
                rw [Matrix.diag, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
                  Fintype.sum_prod_type, Finset.sum_comm]
                simp only [Fintype.sum_prod_type, hIsoA, Matrix.conjTranspose_apply]
        rw [h1]; by_cases hμν : μ = ν
        · subst hμν; rw [hRetA x y μ]; simp [Matrix.trace]
        · rw [hOrthA x y y μ ν (by simpa using hμν)]; simp [hμν]
      have hy : (∑ k : Fin (DA x), ∑ r' : Fin (DA y), ∑ s' : Fin (DB y), ∑ γ : Fin χA,
            star (∑ μ : Fin (M x y), WA x y μ (finProdFinEquiv (γ, k)) r' *
              VB x y μ s' (finProdFinEquiv (α, l))) *
            (∑ ν : Fin (M x y), WA x y ν (finProdFinEquiv (γ, k)) r' *
              VB x y ν s' (finProdFinEquiv (β, l')))) =
          ∑ μ : Fin (M x y), ∑ ν : Fin (M x y),
            (∑ k : Fin (DA x), ∑ γ : Fin χA, ∑ r' : Fin (DA y),
              star (WA x y μ (finProdFinEquiv (γ, k)) r') *
                WA x y ν (finProdFinEquiv (γ, k)) r') *
            (WB x y μ * VB x y ν) (finProdFinEquiv (α, l)) (finProdFinEquiv (β, l')) := by
        have hfac (μ ν : Fin (M x y)) :
            (∑ k : Fin (DA x), ∑ γ : Fin χA, ∑ r' : Fin (DA y),
              star (WA x y μ (finProdFinEquiv (γ, k)) r') *
                WA x y ν (finProdFinEquiv (γ, k)) r') *
            (WB x y μ * VB x y ν) (finProdFinEquiv (α, l)) (finProdFinEquiv (β, l')) =
            ∑ k : Fin (DA x), ∑ r' : Fin (DA y), ∑ s' : Fin (DB y), ∑ γ : Fin χA,
              star (WA x y μ (finProdFinEquiv (γ, k)) r' *
                VB x y μ s' (finProdFinEquiv (α, l))) *
              (WA x y ν (finProdFinEquiv (γ, k)) r' *
                VB x y ν s' (finProdFinEquiv (β, l'))) := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun r' _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_comm]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
          simp only [hWB, Matrix.conjTranspose_apply, star_mul']; ring
        simp_rw [hfac, star_sum, Finset.sum_mul, Finset.mul_sum]
        rw [show (∑ k : Fin (DA x), ∑ r' : Fin (DA y), ∑ s' : Fin (DB y), ∑ γ : Fin χA,
            ∑ μ : Fin (M x y), ∑ ν : Fin (M x y),
              star (WA x y μ (finProdFinEquiv (γ, k)) r' *
                VB x y μ s' (finProdFinEquiv (α, l))) *
              (WA x y ν (finProdFinEquiv (γ, k)) r' *
                VB x y ν s' (finProdFinEquiv (β, l')))) =
            ∑ p : (Fin (DA x) × Fin (DA y) × Fin (DB y) × Fin χA),
              ∑ q : (Fin (M x y) × Fin (M x y)),
                star (WA x y q.1 (finProdFinEquiv (p.2.2.2, p.1)) p.2.1 *
                  VB x y q.1 p.2.2.1 (finProdFinEquiv (α, l))) *
                (WA x y q.2 (finProdFinEquiv (p.2.2.2, p.1)) p.2.1 *
                  VB x y q.2 p.2.2.1 (finProdFinEquiv (β, l'))) by
          simp only [Fintype.sum_prod_type]]
        rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
      rw [hy]; simp_rw [htrA]
      simp [Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [← hLHS, ← hRHS]; exact hsum
  have hdim (y₀ : Fin s) (hM : 0 < M x y₀) : DA y₀ = DA x := by
    let μ₀ : Fin (M x y₀) := ⟨0, hM⟩
    have hS := congrArg (fun K ↦ VB x y₀ μ₀ * K * WB x y₀ μ₀) hMat
    rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single y₀ (fun y _ hy ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun μ _ ↦ ?_)
      rw [← Matrix.mul_assoc, hOrthB x y₀ y μ₀ μ fun h ↦ hy (congrArg Sigma.fst h).symm,
        Matrix.zero_mul, Matrix.zero_mul]) (by simp),
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      Fintype.sum_eq_single μ₀ fun μ hμ ↦ by
        rw [← Matrix.mul_assoc, hOrthB x y₀ y₀ μ₀ μ (by simpa using hμ.symm), Matrix.zero_mul,
          Matrix.zero_mul],
      ← Matrix.mul_assoc (VB x y₀ μ₀), hRetB x y₀ μ₀, Matrix.one_mul, hRetB x y₀ μ₀,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRetB x y₀ μ₀] at hS
    simpa using congrFun (congrFun hS ⟨0, hDB y₀⟩) ⟨0, hDB y₀⟩
  refine ⟨hdim, ?_⟩
  have htr := congrArg Matrix.trace hMat
  have htrL : (∑ y : Fin s, (DA y : ℂ) • ∑ μ : Fin (M x y), WB x y μ * VB x y μ).trace =
      (DA x : ℂ) * ((∑ y : Fin s, M x y * DB y : ℕ) : ℂ) := by
    rw [Matrix.trace_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have hμ (μ : Fin (M x y)) : (WB x y μ * VB x y μ).trace = (DB y : ℂ) := by
      rw [Matrix.trace_mul_comm, hRetB x y μ]; simp [Matrix.trace]
    simp_rw [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    by_cases h0 : M x y = 0
    · simp [h0]
    · rw [hdim y (Nat.pos_of_ne_zero h0)]
  rw [htrL, Matrix.trace_smul, smul_eq_mul, show (1 : Matrix (Fin (χB * DB x))
    (Fin (χB * DB x)) ℂ).trace = ((χB * DB x : ℕ) : ℂ) by simp [Matrix.trace]] at htr
  exact Nat.cast_injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (hDA x).ne') htr)

private theorem oneSite_col_01_of_wordCol (a : Fin r)
    (hCol : IsJointWordColIsometry D.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      (fun a ↦ (D.jointMPO a).blockOp D.spanLength))
    (hO₀ : ∀ i j, ∑ k, (D.O₀ a (k, i))ᴴ * D.O₀ a (k, j) = if i = j then 1 else 0) (x : Fin s)
    (k : Fin (D₀ x)) (l l' : Fin (D₁ x)) (α β : Fin (D.χ₁ a)) :
    (∑ y : Fin s, ∑ r' : Fin (D₀ y), ∑ s' : Fin (D₁ y), ∑ γ : Fin (D.χ₀ a),
      star (∑ μ : Fin (D.M a x y), D.WA₀ a x y μ (finProdFinEquiv (γ, k)) r' *
        D.VA₁ a x y μ s' (finProdFinEquiv (α, l))) *
      (∑ ν : Fin (D.M a x y), D.WA₀ a x y ν (finProdFinEquiv (γ, k)) r' *
        D.VA₁ a x y ν s' (finProdFinEquiv (β, l')))) =
    if l = l' ∧ α = β then 1 else 0 := by
  obtain ⟨x₀, _, _⟩ := D.hM_pos D.unit
  have hd₀ := pos_of_wordTupleSpanTop_one D.hSpan₀ x₀ (D.hD₀ x₀)
  let i₀ : Fin d₀ := ⟨0, hd₀⟩
  let p₀₀ := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁) (.inl i₀)
  let p₁ := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁) (.inr (.inl ⟨x, k, l⟩))
  let p₂ := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁) (.inr (.inl ⟨x, k, l'⟩))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero D.spanLength_pos.ne'
  have hDiag : ∑ w₀, (D.jointMPO a (w₀, p₀₀))ᴴ * D.jointMPO a (w₀, p₀₀) =
      mixedSectorProj D.χ₀ D.χ₁ false a := by
    rw [← (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).sum_comp]
    simp only [jointMPO, p₀₀, jointMixedMPO_equivFin, conjTranspose_submatrix_mul_submatrix]
    ext α' β'; obtain ⟨α', rfl⟩ := finSumFinEquiv.surjective α'
    obtain ⟨β', rfl⟩ := finSumFinEquiv.surjective β'
    rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.conjTranspose_apply, mixedSectorProj, Bool.false_eq_true,
      ↓reduceIte]
    rcases α' with α' | α' <;> rcases β' with β' | β' <;>
      simp only [jointMixedMPOLetter, zero_mul, mul_zero, star_zero, Finset.sum_const_zero,
        add_zero, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      using congrFun (congrFun (hO₀ i₀ i₀) α') β'
  have hOne : ∑ w₀, (D.jointMPO a (w₀, p₁))ᴴ * D.jointMPO a (w₀, p₂) =
      if p₁ = p₂ then mixedSectorProj D.χ₀ D.χ₁ true a else 0 := by
    let u₁ := prefixWord m p₀₀ p₁; let u₂ := prefixWord m p₀₀ p₂
    have hcomp : IsJointChainCompatible d₀ d₁ D₀ D₁ u₁ := fun ⟨t, ht⟩ ↦ by
      have h1 : u₁ ⟨t, by omega⟩ = p₀₀ := by simp [u₁, prefixWord, show t < m by omega]
      rw [h1]; by_cases h2 : t + 1 < m
      · simp [u₁, prefixWord, h2, p₀₀, jointPhysRightSide, jointPhysLeftSide]
      · simp [u₁, prefixWord, h2, p₀₀, p₁, jointPhysRightSide, jointPhysLeftSide]
    have hC := hCol a (u₁ ∘ finCongr hm) (u₂ ∘ finCongr hm)
    have hcomp' : IsJointChainCompatible d₀ d₁ D₀ D₁ (u₁ ∘ finCongr hm) := fun ⟨t, ht⟩ ↦
      hcomp ⟨t, by omega⟩
    have hlast : (u₁ ∘ finCongr hm) ⟨D.spanLength - 1, Nat.sub_lt D.spanLength_pos one_pos⟩ =
        p₁ := by simp [u₁, prefixWord, hm]
    have hbl : ∑ w, ((D.jointMPO a).blockOp D.spanLength (w, u₁ ∘ finCongr hm))ᴴ *
        (D.jointMPO a).blockOp D.spanLength (w, u₂ ∘ finCongr hm) =
        ∑ w, ((D.jointMPO a).blockOp (m + 1) (w, u₁))ᴴ *
          (D.jointMPO a).blockOp (m + 1) (w, u₂) :=
      Fintype.sum_equiv (Equiv.arrowCongr (finCongr hm) (Equiv.refl _)) _ _ fun w ↦ by
        set w' := (finCongr hm).arrowCongr (Equiv.refl _) w
        have hw : w = w' ∘ finCongr hm := funext fun t ↦ by simp [w', Equiv.arrowCongr]
        conv_lhs => rw [hw]
        rw [blockOp_eq_of_eq hm, blockOp_eq_of_eq hm]
    rw [hbl, D.col_prefix_reduce a false p₀₀ (by simp [p₀₀, jointPhysLeftSide]) hDiag m p₁ p₂
      (by simp [p₂, jointPhysLeftSide]), hlast] at hC
    have heq : u₁ ∘ finCongr hm = u₂ ∘ finCongr hm ↔ p₁ = p₂ :=
      ⟨fun h ↦ by simpa [u₁, u₂, prefixWord, hm] using congrFun h ⟨m, by omega⟩,
       fun h ↦ by simp [u₁, u₂, h]⟩
    simpa [heq, hcomp', p₁, jointPhysRightSide] using hC
  rw [← (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).sum_comp] at hOne
  simp only [jointMPO, p₁, p₂, jointMixedMPO_equivFin,
    conjTranspose_submatrix_mul_submatrix] at hOne
  have hent := congrFun (congrFun hOne (finSumFinEquiv (.inr α))) (finSumFinEquiv (.inr β))
  rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hent
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.conjTranspose_apply, jointMixedMPOLetter, mul_zero, star_zero,
    Finset.sum_const_zero, add_zero, zero_add, Fintype.sum_sigma, Fintype.sum_prod_type,
    Matrix.ite_apply, Matrix.zero_apply, mixedSectorProj, ↓reduceIte, Matrix.fromBlocks_apply₂₂,
    Matrix.one_apply, Equiv.apply_eq_iff_eq, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq,
    Prod.mk.injEq, true_and, heq_eq_eq] at hent
  by_cases hl : l = l' <;> by_cases hαβ : α = β <;> simpa [hl, hαβ] using hent

private theorem oneSite_col_10_of_wordCol (a : Fin r)
    (hCol : IsJointWordColIsometry D.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      (fun a ↦ (D.jointMPO a).blockOp D.spanLength))
    (hO₁ : ∀ i j, ∑ k, (D.O₁ a (k, i))ᴴ * D.O₁ a (k, j) = if i = j then 1 else 0) (x : Fin s)
    (k : Fin (D₁ x)) (l l' : Fin (D₀ x)) (α β : Fin (D.χ₀ a)) :
    (∑ y : Fin s, ∑ r' : Fin (D₁ y), ∑ s' : Fin (D₀ y), ∑ γ : Fin (D.χ₁ a),
      star (∑ μ : Fin (D.M a x y), D.WA₁ a x y μ (finProdFinEquiv (γ, k)) r' *
        D.VA₀ a x y μ s' (finProdFinEquiv (α, l))) *
      (∑ ν : Fin (D.M a x y), D.WA₁ a x y ν (finProdFinEquiv (γ, k)) r' *
        D.VA₀ a x y ν s' (finProdFinEquiv (β, l')))) =
    if l = l' ∧ α = β then 1 else 0 := by
  obtain ⟨x₀, _, _⟩ := D.hM_pos D.unit
  have hd₁ := pos_of_wordTupleSpanTop_one D.hSpan₁ x₀ (D.hD₁ x₀)
  let i₁ : Fin d₁ := ⟨0, hd₁⟩
  let p₁₁ := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁) (.inr (.inr (.inr i₁)))
  let p₁ := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁) (.inr (.inr (.inl ⟨x, k, l⟩)))
  let p₂ := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁) (.inr (.inr (.inl ⟨x, k, l'⟩)))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero D.spanLength_pos.ne'
  have hDiag : ∑ w₀, (D.jointMPO a (w₀, p₁₁))ᴴ * D.jointMPO a (w₀, p₁₁) =
      mixedSectorProj D.χ₀ D.χ₁ true a := by
    rw [← (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).sum_comp]
    simp only [jointMPO, p₁₁, jointMixedMPO_equivFin, conjTranspose_submatrix_mul_submatrix]
    ext α' β'; obtain ⟨α', rfl⟩ := finSumFinEquiv.surjective α'
    obtain ⟨β', rfl⟩ := finSumFinEquiv.surjective β'
    rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.conjTranspose_apply, mixedSectorProj, ↓reduceIte]
    rcases α' with α' | α' <;> rcases β' with β' | β' <;>
      simp only [jointMixedMPOLetter, zero_mul, mul_zero, star_zero, Finset.sum_const_zero,
        add_zero, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      using congrFun (congrFun (hO₁ i₁ i₁) α') β'
  have hOne : ∑ w₀, (D.jointMPO a (w₀, p₁))ᴴ * D.jointMPO a (w₀, p₂) =
      if p₁ = p₂ then mixedSectorProj D.χ₀ D.χ₁ false a else 0 := by
    let u₁ := prefixWord m p₁₁ p₁; let u₂ := prefixWord m p₁₁ p₂
    have hcomp : IsJointChainCompatible d₀ d₁ D₀ D₁ u₁ := fun ⟨t, ht⟩ ↦ by
      have h1 : u₁ ⟨t, by omega⟩ = p₁₁ := by simp [u₁, prefixWord, show t < m by omega]
      rw [h1]; by_cases h2 : t + 1 < m
      · simp [u₁, prefixWord, h2, p₁₁, jointPhysRightSide, jointPhysLeftSide]
      · simp [u₁, prefixWord, h2, p₁₁, p₁, jointPhysRightSide, jointPhysLeftSide]
    have hC := hCol a (u₁ ∘ finCongr hm) (u₂ ∘ finCongr hm)
    have hcomp' : IsJointChainCompatible d₀ d₁ D₀ D₁ (u₁ ∘ finCongr hm) := fun ⟨t, ht⟩ ↦
      hcomp ⟨t, by omega⟩
    have hlast : (u₁ ∘ finCongr hm) ⟨D.spanLength - 1, Nat.sub_lt D.spanLength_pos one_pos⟩ =
        p₁ := by simp [u₁, prefixWord, hm]
    have hbl : ∑ w, ((D.jointMPO a).blockOp D.spanLength (w, u₁ ∘ finCongr hm))ᴴ *
        (D.jointMPO a).blockOp D.spanLength (w, u₂ ∘ finCongr hm) =
        ∑ w, ((D.jointMPO a).blockOp (m + 1) (w, u₁))ᴴ *
          (D.jointMPO a).blockOp (m + 1) (w, u₂) :=
      Fintype.sum_equiv (Equiv.arrowCongr (finCongr hm) (Equiv.refl _)) _ _ fun w ↦ by
        set w' := (finCongr hm).arrowCongr (Equiv.refl _) w
        have hw : w = w' ∘ finCongr hm := funext fun t ↦ by simp [w', Equiv.arrowCongr]
        conv_lhs => rw [hw]
        rw [blockOp_eq_of_eq hm, blockOp_eq_of_eq hm]
    rw [hbl, D.col_prefix_reduce a true p₁₁ (by simp [p₁₁, jointPhysLeftSide]) hDiag m p₁ p₂
      (by simp [p₂, jointPhysLeftSide]), hlast] at hC
    have heq : u₁ ∘ finCongr hm = u₂ ∘ finCongr hm ↔ p₁ = p₂ :=
      ⟨fun h ↦ by simpa [u₁, u₂, prefixWord, hm] using congrFun h ⟨m, by omega⟩,
       fun h ↦ by simp [u₁, u₂, h]⟩
    simpa [heq, hcomp', p₁, jointPhysRightSide] using hC
  rw [← (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).sum_comp] at hOne
  simp only [jointMPO, p₁, p₂, jointMixedMPO_equivFin,
    conjTranspose_submatrix_mul_submatrix] at hOne
  have hent := congrFun (congrFun hOne (finSumFinEquiv (.inl α))) (finSumFinEquiv (.inl β))
  rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hent
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.conjTranspose_apply, jointMixedMPOLetter, mul_zero, star_zero,
    Finset.sum_const_zero, add_zero, zero_add, Fintype.sum_sigma, Fintype.sum_prod_type,
    Matrix.ite_apply, Matrix.zero_apply, mixedSectorProj, Bool.false_eq_true, ↓reduceIte,
    Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Equiv.apply_eq_iff_eq, Sum.inr.injEq,
    Sum.inl.injEq, Sigma.mk.injEq, Prod.mk.injEq, true_and, heq_eq_eq] at hent
  by_cases hl : l = l' <;> by_cases hαβ : α = β <;> simpa [hl, hαβ] using hent

/-- **Weighted multiplicity-sum and bond-dimension preservation from blocked-word column-isometry:**
using only one-site column-isometry of `D.O₀ a` together with `D.VA₀ a = (D.WA₀ a)ᴴ` and
`D.VA₁ a = (D.WA₁ a)ᴴ`, `IsJointWordColIsometry` forces `0 < D.M a x y → D₀ y = D₀ x` and
`∀ x, ∑ y, D.M a x y * D₁ y = D.χ₁ a * D₁ x`.
Source: Böhm--Nill--Szlachányi Def. 2.1; GLM23, Section 5 and Appendix B. -/
theorem sum_M_mul_D₁_eq_of_isJointWordColIsometry
    (hCol : IsJointWordColIsometry D.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      (fun a ↦ (D.jointMPO a).blockOp D.spanLength))
    (a : Fin r) (hO₀ : ∀ i j, ∑ k, (D.O₀ a (k, i))ᴴ * D.O₀ a (k, j) = if i = j then 1 else 0)
    (hIsoA₀ : ∀ x y μ, D.VA₀ a x y μ = (D.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ x y μ, D.VA₁ a x y μ = (D.WA₁ a x y μ)ᴴ) :
    (∀ x y, 0 < D.M a x y → D₀ y = D₀ x) ∧
    (∀ x : Fin s, ∑ y : Fin s, D.M a x y * D₁ y = D.χ₁ a * D₁ x) := by
  have h (x : Fin s) := dim_and_weighted_sum_of_col_oneSite D.hD₀ D.hD₁ (D.VA₀ a) (D.WA₀ a)
    (D.VA₁ a) (D.WA₁ a) hIsoA₀ hIsoA₁ (fun x y μ ↦ (D.hA₀ a x).retract ⟨y, μ⟩)
    (fun x _ _ _ _ h ↦ (D.hA₀ a x).orthogonal _ _ h) (fun x y μ ↦ (D.hA₁ a x).retract ⟨y, μ⟩)
    (fun x _ _ _ _ h ↦ (D.hA₁ a x).orthogonal _ _ h) x (D.oneSite_col_01_of_wordCol a hCol hO₀ x)
  exact ⟨fun x y hM ↦ (h x).1 y hM, fun x ↦ (h x).2⟩

/-- **Multiplicity-sum trace constraint from blocked-word sector column-isometry:**
whenever both `D.O₀ a` and `D.O₁ a` are one-site column-isometric and `D.VA₀ a = (D.WA₀ a)ᴴ`,
`D.VA₁ a = (D.WA₁ a)ᴴ`, `IsJointWordColIsometry` forces `∀ x, ∑ y, D.M a x y = D.χ₁ a`.
Source: Böhm--Nill--Szlachányi Def. 2.1; GLM23, Section 5 and Appendix B. -/
theorem sum_M_eq_bondDim_of_isJointWordColIsometry
    (hCol : IsJointWordColIsometry D.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      (fun a ↦ (D.jointMPO a).blockOp D.spanLength))
    (a : Fin r) (hO₀ : ∀ i j, ∑ k, (D.O₀ a (k, i))ᴴ * D.O₀ a (k, j) = if i = j then 1 else 0)
    (hO₁ : ∀ i j, ∑ k, (D.O₁ a (k, i))ᴴ * D.O₁ a (k, j) = if i = j then 1 else 0)
    (hIsoA₀ : ∀ x y μ, D.VA₀ a x y μ = (D.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ x y μ, D.VA₁ a x y μ = (D.WA₁ a x y μ)ᴴ)
    (x : Fin s) : ∑ y : Fin s, D.M a x y = D.χ₁ a := by
  have h01 := (D.sum_M_mul_D₁_eq_of_isJointWordColIsometry hCol a hO₀ hIsoA₀ hIsoA₁).2 x
  have h10 := (dim_and_weighted_sum_of_col_oneSite D.hD₁ D.hD₀ (D.VA₁ a) (D.WA₁ a)
    (D.VA₀ a) (D.WA₀ a) hIsoA₁ hIsoA₀ (fun x y μ ↦ (D.hA₁ a x).retract ⟨y, μ⟩)
    (fun x _ _ _ _ h ↦ (D.hA₁ a x).orthogonal _ _ h) (fun x y μ ↦ (D.hA₀ a x).retract ⟨y, μ⟩)
    (fun x _ _ _ _ h ↦ (D.hA₀ a x).orthogonal _ _ h) x
    (D.oneSite_col_10_of_wordCol a hCol hO₁ x)).1
  have hrew : ∑ y : Fin s, D.M a x y * D₁ y = (∑ y : Fin s, D.M a x y) * D₁ x := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h0 : D.M a x y = 0
    · simp [h0]
    · rw [h10 y (Nat.pos_of_ne_zero h0)]
  rw [hrew] at h01
  exact Nat.eq_of_mul_eq_mul_right (D.hD₁ x) h01

/-- **Trace obstruction against BNS weak-Hopf axioms (first antipode / column multiplicity sum):**
under complete endpoint fusion, one-site row-isometry of `D.O₁ a`, and isometric action maps
`VA = WAᴴ`, any violation `∑ x, D.M a x y ≠ D.χ₀ a` (such as `Rep(S₃)` on its regular module
`s = 3`, where `∑ x, M(σ, x, 0) = 1 ≠ 2 = χ(σ)`) provably rules out `IsBNSWeakHopfData` for the
unweighted conjugate-transpose antipode `S(X) = (σ X)ᴴ`.
Source: Böhm--Nill--Szlachányi Def. 2.1; GLM23, Section 5 and Appendix B. -/
theorem not_isBNSWeakHopfData_of_sum_M_col_ne_bondDim
    (hComp₀ : ∀ a b, ∑ c, ∑ μ, D.WF₀ a b c μ * D.VF₀ a b c μ = 1)
    (hComp₁ : ∀ a b, ∑ c, ∑ μ, D.WF₁ a b c μ * D.VF₁ a b c μ = 1)
    (a : Fin r) (hO₁ : ∀ i j, ∑ k, D.O₁ a (i, k) * (D.O₁ a (j, k))ᴴ = if i = j then 1 else 0)
    (hIsoA₀ : ∀ x y μ, D.VA₀ a x y μ = (D.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ x y μ, D.VA₁ a x y μ = (D.WA₁ a x y μ)ᴴ)
    (y : Fin s) (hne : ∑ x : Fin s, D.M a x y ≠ D.χ₀ a) :
    ¬ IsBNSWeakHopfData D.boundaryStar D.weakHopfRepresentation.pullThrough
        D.weakHopfRepresentation.integral := fun hBNS ↦
  hne (D.sum_M_eq_bondDim_of_isJointWordRowIsometry
    ((D.first_second_antipode_iff_wordIsometry hComp₀ hComp₁).1.1 hBNS.2.2.2.2.2.2.2.2.2.2.1)
    a hO₁ hIsoA₀ hIsoA₁ y)

/-- **Trace obstruction against BNS weak-Hopf axioms (second antipode / row multiplicity sum):**
under complete endpoint fusion, one-site column-isometry of `D.O₀ a` and `D.O₁ a`, and isometric
action maps `VA = WAᴴ`, any violation `∑ y, D.M a x y ≠ D.χ₁ a` provably rules out
`IsBNSWeakHopfData` for the unweighted conjugate-transpose antipode `S(X) = (σ X)ᴴ`.
Source: Böhm--Nill--Szlachányi Def. 2.1; GLM23, Section 5 and Appendix B. -/
theorem not_isBNSWeakHopfData_of_sum_M_row_ne_bondDim
    (hComp₀ : ∀ a b, ∑ c, ∑ μ, D.WF₀ a b c μ * D.VF₀ a b c μ = 1)
    (hComp₁ : ∀ a b, ∑ c, ∑ μ, D.WF₁ a b c μ * D.VF₁ a b c μ = 1)
    (a : Fin r) (hO₀ : ∀ i j, ∑ k, (D.O₀ a (k, i))ᴴ * D.O₀ a (k, j) = if i = j then 1 else 0)
    (hO₁ : ∀ i j, ∑ k, (D.O₁ a (k, i))ᴴ * D.O₁ a (k, j) = if i = j then 1 else 0)
    (hIsoA₀ : ∀ x y μ, D.VA₀ a x y μ = (D.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ x y μ, D.VA₁ a x y μ = (D.WA₁ a x y μ)ᴴ)
    (x : Fin s) (hne : ∑ y : Fin s, D.M a x y ≠ D.χ₁ a) :
    ¬ IsBNSWeakHopfData D.boundaryStar D.weakHopfRepresentation.pullThrough
        D.weakHopfRepresentation.integral := fun hBNS ↦
  hne (D.sum_M_eq_bondDim_of_isJointWordColIsometry
    ((D.first_second_antipode_iff_wordIsometry hComp₀ hComp₁).2.1 hBNS.2.2.2.2.2.2.2.2.2.2.2.1)
    a hO₀ hO₁ hIsoA₀ hIsoA₁ x)

end JointMixedFusionData

end MPSTensor.MPOSymmetry
