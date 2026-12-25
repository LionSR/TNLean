/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.SquareLattice.SquareLatticeBoundaryRFP
public import QICLean.Algebra.Kronecker.FiniteKroneckerProduct
import QICLean.Algebra.Word.OrderedProduct

/-!
# Fixed points of the transfer operator of a group-isometric PEPS

Let `U` be a unitary representation of a finite group `G` on `ℂ^D` with `tr U_g = 0` for `g ≠ 1`,
that is, a multiple of the regular representation. The square-lattice tensor that projects its four
virtual legs onto the invariants of `U ⊗ Ū ⊗ U ⊗ Ū` describes the quantum double of `G` at its
renormalization fixed point.

Its transfer operator on a ring of `N` sites is
`T(ρ) = ∑_g D^{-N} tr(U_g^{⊗N †} ρ) U_g^{⊗N}`,
the orthogonal projection onto the span of the operators `U_g^{⊗N}`. These are linearly independent,
so `T` has exactly `|G|` independent fixed points, although `ρ ↦ U_a^{⊗N} ρ U_b^{⊗N †}` maps fixed
points to fixed points for all `|G|²` pairs `(a, b)`.

**Scope restriction (renormalization fixed point):** the source asserts the number of fixed points
for a whole topological phase. The statements here treat the group-isometric tensor of a unitary
representation whose characters vanish away from the identity. Documented in
`docs/paper-gaps/rmp_peps_transfer_fixed_points_scope.tex`.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section III.B, lines 1560–1561](https://arxiv.org/abs/2011.12127)
-/

@[expose] public section

open scoped Matrix BigOperators

namespace TNLean.PEPS

variable {G : Type*} [Group G] [Fintype G] {D : ℕ}

/-- The **group-isometric tensor** of a representation `U` on the square lattice: the projection of
the four virtual legs onto the invariants of `U ⊗ Ū ⊗ U ⊗ Ū`, with the factor `√|G| / D` that makes
the largest eigenvalue of its transfer operator equal to one. Source: arXiv:2011.12127, line 1560.
-/
noncomputable def groupIsometricTensor (U : G →* Matrix (Fin D) (Fin D) ℂ) :
    Fin D → Fin D → Fin D → Fin D → Fin (D * D * (D * D)) → ℂ := fun l r u b s =>
  let p := finProdFinEquiv.symm s
  let h := finProdFinEquiv.symm p.1
  let v := finProdFinEquiv.symm p.2
  ((D * √(Fintype.card G) : ℝ) : ℂ)⁻¹ *
    ∑ g, U g l h.1 * star (U g r h.2) * (U g u v.1 * star (U g b v.2))

variable {U : G →* Matrix (Fin D) (Fin D) ℂ}

omit [Fintype G] in
private theorem sum_mul_star_apply (hU : ∀ g, (U g)ᴴ = U g⁻¹) (g h : G) (i j : Fin D) :
    ∑ x, U g i x * star (U h j x) = U (g * h⁻¹) i j := by
  rw [map_mul, ← hU, Matrix.mul_apply]
  rfl

private theorem localTransferMatrix_groupIsometricTensor (hU : ∀ g, (U g)ᴴ = U g⁻¹)
    (u b u' b' l l' r r' : Fin D) :
    localTransferMatrix (groupIsometricTensor U) u b u' b' (finProdFinEquiv (l, l'))
        (finProdFinEquiv (r, r')) =
      ((D : ℂ) * D)⁻¹ * ∑ g, U g l l' * star (U g r r') * (U g u u' * star (U g b b')) := by
  set c : ℂ := ((D * √(Fintype.card G) : ℝ) : ℂ)⁻¹ with hc
  have hcc : c * star c * Fintype.card G = ((D : ℂ) * D)⁻¹ := by
    have h0 : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h1 : (D * √(Fintype.card G) : ℝ)⁻¹ * (D * √(Fintype.card G) : ℝ)⁻¹ * Fintype.card G =
        ((D : ℝ) * D)⁻¹ := by
      rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_inv, mul_assoc,
        inv_mul_cancel₀ h0, mul_one]
    have h2 : star c = c := by
      rw [hc, ← Complex.ofReal_inv]
      exact Complex.conj_ofReal _
    rw [h2, hc, ← Complex.ofReal_inv]
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
      congrArg Complex.ofReal h1
  have hstar : ∀ g h : G, ∀ i j : Fin D,
      ∑ x, star (U g i x) * U h j x = star (U (g * h⁻¹) i j) := fun g h i j => by
    rw [← sum_mul_star_apply hU, star_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [star_mul', star_star]
  have hprod : ∀ α β : Fin D → ℂ, ∑ p : Fin D × Fin D, α p.1 * β p.2 = (∑ x, α x) * ∑ x, β x :=
    fun α β => by rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  calc _ = ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D,
          (c * ∑ g, U g l p.1 * star (U g r p.2) * (U g u q.1 * star (U g b q.2))) *
            star (c * ∑ h, U h l' p.1 * star (U h r' p.2) *
              (U h u' q.1 * star (U h b' q.2))) := by
        rw [localTransferMatrix_finProdFinEquiv_apply, ← finProdFinEquiv.sum_comp,
          Fintype.sum_prod_type, ← finProdFinEquiv.sum_comp]
        refine Finset.sum_congr rfl fun p _ => (finProdFinEquiv.sum_comp _).symm.trans ?_
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [groupIsometricTensor, Equiv.symm_apply_apply]
        rfl
    _ = ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, ∑ g, ∑ h, c * star c *
          (((U g l p.1 * star (U h l' p.1)) * (star (U g r p.2) * U h r' p.2)) *
            ((U g u q.1 * star (U h u' q.1)) * (star (U g b q.2) * U h b' q.2))) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [star_mul', star_sum, mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [star_mul', star_star]
        ring
    _ = ∑ g, ∑ h, ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, c * star c *
          (((U g l p.1 * star (U h l' p.1)) * (star (U g r p.2) * U h r' p.2)) *
            ((U g u q.1 * star (U h u' q.1)) * (star (U g b q.2) * U h b' q.2))) := by
        rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    _ = ∑ g, ∑ h, c * star c * (((∑ x, U g l x * star (U h l' x)) *
            ∑ x, star (U g r x) * U h r' x) *
          ((∑ x, U g u x * star (U h u' x)) * ∑ x, star (U g b x) * U h b' x)) := by
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
        rw [← hprod, ← hprod, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ h : G, c * star c *
          ∑ g, U g l l' * star (U g r r') * (U g u u' * star (U g b b')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Finset.mul_sum]
        simp only [sum_mul_star_apply hU, hstar]
        exact congrArg _ (Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun g => rfl)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcc]
        ring

private theorem prod_ofFn_sum_smul_of_orthogonal {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {Q : ι → Matrix m m ℂ}
    (hQ : ∀ i j, Q i * Q j = if i = j then Q i else 0) {N : ℕ} (a : Fin (N + 1) → ι → ℂ) :
    (List.ofFn fun k => ∑ i, a k i • Q i).prod = ∑ i, (∏ k, a k i) • Q i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hQ, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul, Fin.prod_univ_succ (n := N + 1)]
    rw [mul_comm]

section FixedPoints

variable [NeZero D] {N : ℕ} [NeZero N]

omit [Fintype G] [NeZero D] in
private theorem trace_conjTranspose_mul [DecidableEq G] (hU : ∀ g, (U g)ᴴ = U g⁻¹)
    (htr : ∀ g, g ≠ 1 → (U g).trace = 0) (g h : G) :
    ((U g)ᴴ * U h).trace = if g = h then (D : ℂ) else 0 := by
  rw [hU, ← map_mul]
  split_ifs with hgh
  · simp [hgh]
  · exact htr _ fun h1 => hgh (inv_mul_eq_one.mp h1)

/-- **The transfer operator of the group-isometric tensor** is
`T(ρ) = ∑_g D^{-N} tr(U_g^{⊗N †} ρ) U_g^{⊗N}`. Source: arXiv:2011.12127, line 1560. -/
theorem rowTransferOperator_groupIsometricTensor (hU : ∀ g, (U g)ᴴ = U g⁻¹)
    (htr : ∀ g, g ≠ 1 → (U g).trace = 0) (ρ : Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ) :
    rowTransferOperator (groupIsometricTensor U) N ρ =
      ∑ g, (((D : ℂ) ^ N)⁻¹ * ((Matrix.piKronecker fun _ : Fin N => U g)ᴴ * ρ).trace) •
        Matrix.piKronecker fun _ : Fin N => U g := by
  classical
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  let Q : G → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := fun g =>
    Matrix.of fun p q => (D : ℂ)⁻¹ * (U g p.1 p.2 * star (U g q.1 q.2))
  have hsum : ∀ g h, ∑ p : Fin D × Fin D, star (U g p.1 p.2) * U h p.1 p.2 =
      if g = h then (D : ℂ) else 0 := fun g h => by
    rw [← trace_conjTranspose_mul hU htr, Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have hQ : ∀ g h, Q g * Q h = if g = h then Q g else 0 := fun g h => by
    ext p q
    have h1 : (Q g * Q h) p q = (D : ℂ)⁻¹ * (D : ℂ)⁻¹ * (U g p.1 p.2 * star (U h q.1 q.2)) *
        ∑ x : Fin D × Fin D, star (U g x.1 x.2) * U h x.1 x.2 := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp only [Q, Matrix.of_apply]; ring
    rw [h1, hsum]
    split_ifs with hgh
    · subst hgh
      simp only [Q, Matrix.of_apply]
      field_simp
    · simp
  have hQtr : ∀ g, (Q g).trace = 1 := fun g => by
    have h1 : (Q g).trace = (D : ℂ)⁻¹ * ∑ x : Fin D × Fin D, star (U g x.1 x.2) * U g x.1 x.2 := by
      rw [Matrix.trace, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by
        simp only [Q, Matrix.of_apply, Matrix.diag_apply]; ring
    rw [h1, hsum, ite_eq_left rfl, inv_mul_cancel₀ hD]
  have hT : ∀ u b u' b' : Fin N → Fin D,
      (List.ofFn fun k => localTransferMatrix (groupIsometricTensor U) (u k) (b k) (u' k)
        (b' k)).prod.trace =
      ∑ g, ∏ k, (D : ℂ)⁻¹ * (U g (u k) (u' k) * star (U g (b k) (b' k))) := by
    intro u b u' b'
    have h1 : ∀ k, Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv.symm
        (localTransferMatrix (groupIsometricTensor U) (u k) (b k) (u' k) (b' k)) =
        ∑ g, ((D : ℂ)⁻¹ * (U g (u k) (u' k) * star (U g (b k) (b' k)))) • Q g := fun k => by
      ext ⟨l, l'⟩ ⟨r, r'⟩
      rw [Matrix.sum_apply]
      refine (localTransferMatrix_groupIsometricTensor hU _ _ _ _ _ _ _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Q, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_inv]
      ring
    have h3 : ∀ P : Matrix (Fin (D * D)) (Fin (D * D)) ℂ,
        (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv.symm P).trace = P.trace := fun P =>
      finProdFinEquiv.sum_comp fun i => P i i
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    rw [← h3, map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, h1]
    rw [prod_ofFn_sum_smul_of_orthogonal hQ, Matrix.trace_sum]
    simp only [Matrix.trace_smul, hQtr, smul_eq_mul, mul_one]
  ext u u'
  simp only [rowTransferOperator_apply, hT, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.piKronecker_apply, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.trace, Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Matrix.conjTranspose_apply, Matrix.piKronecker_apply, star_prod, inv_pow]
  ring

omit [Fintype G] [NeZero D] in
private theorem trace_piKronecker_conjTranspose_mul [DecidableEq G] (hU : ∀ g, (U g)ᴴ = U g⁻¹)
    (htr : ∀ g, g ≠ 1 → (U g).trace = 0) (g h : G) :
    ((Matrix.piKronecker fun _ : Fin N => U g)ᴴ * Matrix.piKronecker fun _ : Fin N => U h).trace =
      if g = h then (D : ℂ) ^ N else 0 := by
  rw [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
  simp only [trace_conjTranspose_mul hU htr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs
  · rfl
  · exact zero_pow (NeZero.ne N)

omit [Fintype G] in
/-- The operators `U_g^{⊗N}` are linearly independent. -/
theorem linearIndependent_piKronecker_of_trace_eq_zero [Finite G] (hU : ∀ g, (U g)ᴴ = U g⁻¹)
    (htr : ∀ g, g ≠ 1 → (U g).trace = 0) :
    LinearIndependent ℂ fun g : G => Matrix.piKronecker fun _ : Fin N => U g := by
  classical
  have := Fintype.ofFinite G
  rw [Fintype.linearIndependent_iff]
  intro c hc h
  have h1 := congrArg (fun X => ((Matrix.piKronecker fun _ : Fin N => U h)ᴴ * X).trace) hc
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    trace_piKronecker_conjTranspose_mul hU htr, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Matrix.trace_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_right
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne D)))

/-- **The fixed points of the transfer operator** of the group-isometric tensor are the linear
combinations of the operators `U_g^{⊗N}`. Source: arXiv:2011.12127, line 1560. -/
theorem isRowTransferFixedPoint_groupIsometricTensor_iff (hU : ∀ g, (U g)ᴴ = U g⁻¹)
    (htr : ∀ g, g ≠ 1 → (U g).trace = 0) (ρ : Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ) :
    IsRowTransferFixedPoint (groupIsometricTensor U) N ρ ↔
      ρ ∈ Submodule.span ℂ (Set.range fun g : G => Matrix.piKronecker fun _ : Fin N => U g) := by
  classical
  constructor
  · intro h
    rw [← h.symm.symm, rowTransferOperator_groupIsometricTensor hU htr]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  · intro h
    refine LinearMap.eqOn_span (f := rowTransferOperator (groupIsometricTensor U) N)
      (g := LinearMap.id) ?_ h
    rintro _ ⟨g, rfl⟩
    simp only [rowTransferOperator_groupIsometricTensor hU htr,
      trace_piKronecker_conjTranspose_mul hU htr, mul_ite, mul_zero, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, LinearMap.id_apply]
    rw [inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne D))), one_smul]

/-- **There are exactly `|G|` independent fixed points**, not `|G|²`.
Source: arXiv:2011.12127, line 1560. -/
theorem finrank_fixedPoints_rowTransferOperator_groupIsometricTensor (hU : ∀ g, (U g)ᴴ = U g⁻¹)
    (htr : ∀ g, g ≠ 1 → (U g).trace = 0) :
    Module.finrank ℂ (LinearMap.eqLocus (rowTransferOperator (groupIsometricTensor U) N)
      LinearMap.id) = Fintype.card G := by
  rw [← finrank_span_eq_card (linearIndependent_piKronecker_of_trace_eq_zero (N := N) hU htr)]
  exact congrArg (fun S : Submodule ℂ _ => Module.finrank ℂ S)
    (Submodule.ext fun ρ => isRowTransferFixedPoint_groupIsometricTensor_iff hU htr ρ)

omit [Fintype G] [NeZero D] [NeZero N] in
/-- The pair `(a, b)` maps the fixed point of `h` to the one of `a h b⁻¹`; the `|G|²` pairs give
only `|G|` different fixed points. Source: arXiv:2011.12127, line 1560. -/
theorem piKronecker_mul_mul_conjTranspose (hU : ∀ g, (U g)ᴴ = U g⁻¹) (a b h : G) :
    (Matrix.piKronecker fun _ : Fin N => U a) * (Matrix.piKronecker fun _ : Fin N => U h) *
        (Matrix.piKronecker fun _ : Fin N => U b)ᴴ =
      Matrix.piKronecker fun _ : Fin N => U (a * h * b⁻¹) := by
  simp only [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul, hU, map_mul]

end FixedPoints

end TNLean.PEPS
