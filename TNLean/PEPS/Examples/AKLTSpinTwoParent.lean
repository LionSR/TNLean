/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.AKLT
public import TNLean.PEPS.Examples.ValenceBondSolid
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Spin-2 AKLT tensor, irreducible SU(2) representation, and torus parent Hamiltonian

Formalizes for the 2D AKLT PEPS (Affleck–Kennedy–Lieb–Tasaki 1987, 1988; arXiv:2011.12127,
Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2432–2437): spin-2 isometry \(V\),
compressed \(d = 5\) tensor \(A^{(2)}\) and sitewise map \(V^{\otimes |V|}\), irreducible
unitary representation \(D^{(2)} : \mathrm{SU}(2) \to^* \mathrm{U}(5)\) with generators and
Casimir \(6 I_5\), rank-9 \(\mathrm{SU}(2)\)-invariant \(P_{S=4}\), frustration-free
annihilation of `akltSpin2PEPS` by \(H_{\mathrm{AKLT}}\), and uniqueness of this zero-energy state.

**Scope restriction (torus size):** The projected-singlet expansion, the frustration-free
annihilation and the uniqueness assume torus periods \(\ge 3\) (`stateCoeff_akltPEPS`;
`docs/paper-gaps/rmp_peps_examples_small_torus.tex`).
-/

@[expose] public section

open scoped Kronecker ComplexOrder
open Matrix ManyBody
namespace TNLean.PEPS
open ValenceBond
local notation "Leg4" => Fin 4 → Fin 2
local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "M5" => Matrix (Fin 5) (Fin 5) ℂ
local notation "SU2" => Matrix.specialUnitaryGroup (Fin 2) ℂ

/-! ### Orthonormal spin-2 isometry and compressed `d = 5` AKLT PEPS -/

/-- The isometry from the symmetric space of dimension `n + 1` into the configurations graded by the
weight `w`. -/
noncomputable def weightIsometry {α : Type} [Fintype α] (n : ℕ) (w : α → ℕ) :
    Matrix α (Fin (n + 1)) ℂ := Matrix.of fun s m =>
  if w s = m.val then (Real.sqrt (Nat.choose n m.val : ℝ) : ℂ)⁻¹ else 0
private theorem weightIsometry_conjTranspose_apply {α : Type} [Fintype α] (n : ℕ) (w : α → ℕ)
    (m : Fin (n + 1)) (s : α) : (weightIsometry n w)ᴴ m s = weightIsometry n w s m := by
  simp only [conjTranspose_apply, weightIsometry, of_apply]
  split_ifs <;> simp [star_inv₀, Complex.conj_ofReal]
private theorem weightIsometry_conjTranspose_mul_self {α : Type} [Fintype α] (n : ℕ) (w : α → ℕ)
    (hc : ∀ m : Fin (n + 1), (Finset.univ.filter fun s => w s = m.val).card = Nat.choose n m.val) :
    (weightIsometry n w)ᴴ * weightIsometry n w = 1 := by
  ext m k; rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [weightIsometry_conjTranspose_apply, weightIsometry, of_apply]; by_cases hmk : m = k
  · subst hmk; rw [ite_eq_left rfl]
    have hsq : (Real.sqrt (Nat.choose n m.val : ℝ) : ℂ)⁻¹ * (Real.sqrt (Nat.choose n m.val : ℝ) :
        ℂ)⁻¹ = (Nat.choose n m.val : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_natCast]
    rw [Finset.sum_congr rfl fun s _ => show _ = if w s = m.val then (Nat.choose n m.val : ℂ)⁻¹
        else 0 by by_cases hs : w s = m.val <;> simp [hs, hsq], Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hc]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp m.isLt)).ne')
  · rw [ite_eq_right hmk]; exact Finset.sum_eq_zero fun s _ => by
      by_cases h1 : w s = m.val <;> by_cases h2 : w s = k.val <;> simp_all [Fin.ext_iff]
private theorem weightIsometry_mul_conjTranspose {α : Type} [Fintype α] (n : ℕ) (w : α → ℕ)
    (hle : ∀ s, w s < n + 1) : weightIsometry n w * (weightIsometry n w)ᴴ =
      Matrix.of fun s t => if w s = w t then (Nat.choose n (w t) : ℂ)⁻¹ else 0 := by
  ext s t; rw [Matrix.mul_apply, of_apply]
  simp_rw [weightIsometry_conjTranspose_apply, weightIsometry, of_apply]
  rw [Finset.sum_eq_single (⟨w s, hle s⟩ : Fin (n + 1)) (fun m _ hm => by
    simp [show w s ≠ m.val from fun h => hm (Fin.ext h.symm)]) (by simp)]
  by_cases hst : w s = w t
  · simp [hst, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · simp [hst, Ne.symm hst]
private theorem dotProduct_star_self_re {ι : Type} [Fintype ι] (f : ι → ℂ) : (star f ⬝ᵥ f).re =
    ∑ i, Complex.normSq (f i) := by simp only [dotProduct, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re]
private theorem sum_prod_mul_prod {V α : Type} [Fintype V] [DecidableEq V] [Fintype α]
    (f g : V → α → ℂ) : (∑ τ : V → α, (∏ v, f v (τ v)) * ∏ v, g v (τ v)) = ∏ v, ∑ m, f v m *
      g v m := by
  simp_rw [← Finset.prod_mul_distrib]; exact (Fintype.prod_sum fun v m => f v m * g v m).symm
private theorem prod_fin4_ite {R : Type} [CommMonoid R] (s : Leg4) (a b : R) :
    (∏ k : Fin 4, if s k = 1 then b else a) = b ^ legWeight s * a ^ (4 - legWeight s) := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
    (p := fun k => s k = 1)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, show (Finset.univ.filter fun k : Fin 4
    => ¬s k = 1).card = 4 - legWeight s by
      simp only [Finset.card_univ, Fintype.card_fin] at h; rw [legWeight]; omega]; rfl
theorem card_legWeight_eq (m : Fin 5) : (Finset.univ.filter fun s : Leg4 =>
    legWeight s = m.val).card = Nat.choose 4 m.val := by revert m; decide +kernel
private theorem legWeight_lt_five (s : Leg4) : legWeight s < 5 :=
  Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))
/-- Source: arXiv:2011.12127, Appendix A, lines 2432–2437.
Spin-2 isometry \(V_{s, m} = \binom{4}{m}^{-1/2} \delta_{|s|, m}\) and compressed \(d = 5\)
AKLT site matrix \(A^{(2)} = V^\dagger \Pi_{\mathrm{sym}} L\). -/
noncomputable def spinTwoIsometry : Matrix Leg4 (Fin 5) ℂ := weightIsometry 4 legWeight
theorem spinTwoIsometry_conjTranspose_mul_self : spinTwoIsometryᴴ * spinTwoIsometry = 1 :=
  weightIsometry_conjTranspose_mul_self 4 legWeight card_legWeight_eq
theorem spinTwoIsometry_mul_conjTranspose : spinTwoIsometry * spinTwoIsometryᴴ = symProjector := by
  rw [spinTwoIsometry, weightIsometry_mul_conjTranspose 4 legWeight legWeight_lt_five]
  ext s t; simp [symProjector_apply, one_div]
theorem spinTwoIsometry_conjTranspose_mul_symProjector : spinTwoIsometryᴴ * symProjector =
    spinTwoIsometryᴴ := by rw [← spinTwoIsometry_mul_conjTranspose, ← Matrix.mul_assoc,
      spinTwoIsometry_conjTranspose_mul_self, Matrix.one_mul]
noncomputable def akltSpin2SiteMatrix : Matrix (Fin 5) Leg4 ℂ :=
  spinTwoIsometryᴴ * (symProjector * akltLegs)
noncomputable def akltSpin2SiteTensor (α β γ δ : Fin 2) (m : Fin 5) : ℂ :=
  akltSpin2SiteMatrix m ![α, β, γ, δ]
theorem akltSpin2SiteTensor_apply (α β γ δ : Fin 2) (m : Fin 5) : akltSpin2SiteTensor α β γ δ m =
    if m.val = α.val + β.val + (1 - γ.val) + (1 - δ.val) then (-1 : ℂ) ^ (γ.val + δ.val) *
      (Real.sqrt (Nat.choose 4 m.val : ℝ) : ℂ)⁻¹ else 0 := by
  rw [akltSpin2SiteTensor, akltSpin2SiteMatrix, ← Matrix.mul_assoc,
    spinTwoIsometry_conjTranspose_mul_symProjector, Matrix.mul_apply, Finset.sum_eq_single
      ![α, β, 1 - γ, 1 - δ] (fun j _ hj => by rw [akltLegs_apply, ite_eq_right (by simpa using hj),
      mul_zero]) (by simp), akltLegs_apply, ite_eq_left (by simp), spinTwoIsometry,
    weightIsometry_conjTranspose_apply, weightIsometry, of_apply, legWeight_vec]
  simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  by_cases h : m.val = α.val + β.val + (1 - γ.val) + (1 - δ.val) <;> simp [h, Ne.symm, mul_comm]
section TorusEmbedding
variable (width height : ℕ) [NeZero width] [NeZero height]
local notation "TV" => TorusVertex width height
/-- Sitewise isometry \(V^{\otimes |V|}\) and compressed \(d = 5\) spin-2 AKLT PEPS on the torus. -/
noncomputable def sitewiseSpinTwoIsometry : Matrix (TV → Fin 16) (TV → Fin 5) ℂ :=
  Matrix.of fun σ τ => ∏ v, spinTwoIsometry (finFunctionFinEquiv.symm (σ v)) (τ v)
private theorem sitewise_conjTranspose_apply (τ : TV → Fin 5) (σ : TV → Fin 16) :
    (sitewiseSpinTwoIsometry width height)ᴴ τ σ = ∏ v, spinTwoIsometryᴴ (τ v)
      (finFunctionFinEquiv.symm (σ v)) := by simp [conjTranspose_apply, sitewiseSpinTwoIsometry]
theorem sitewiseSpinTwoIsometry_conjTranspose_mul_self :
    (sitewiseSpinTwoIsometry width height)ᴴ * sitewiseSpinTwoIsometry width height = 1 := by
  ext τ₁ τ₂; rw [Matrix.mul_apply, Matrix.one_apply]; simp_rw [sitewise_conjTranspose_apply,
    sitewiseSpinTwoIsometry, of_apply]
  refine (sum_prod_mul_prod (fun v s => spinTwoIsometryᴴ (τ₁ v) (finFunctionFinEquiv.symm s))
    (fun v s => spinTwoIsometry (finFunctionFinEquiv.symm s) (τ₂ v))).trans
    ((Finset.prod_congr rfl fun v _ => show _ = (1 : M5) (τ₁ v) (τ₂ v) by
      rw [← congrFun (congrFun spinTwoIsometry_conjTranspose_mul_self (τ₁ v)) (τ₂ v),
        Matrix.mul_apply]
      exact Fintype.sum_equiv finFunctionFinEquiv.symm _ (fun s => spinTwoIsometryᴴ (τ₁ v) s *
        spinTwoIsometry s (τ₂ v)) fun _ => rfl).trans
      (by simp [Matrix.one_apply, Finset.prod_boole, funext_iff]))
theorem sitewiseSpinTwoIsometry_inner (ψ φ : (TV → Fin 5) → ℂ) :
    star (sitewiseSpinTwoIsometry width height *ᵥ ψ) ⬝ᵥ (sitewiseSpinTwoIsometry width height *ᵥ φ)
      = star ψ ⬝ᵥ φ := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    sitewiseSpinTwoIsometry_conjTranspose_mul_self, one_mulVec]
section
variable [Fact (1 < width)] [Fact (1 < height)]
noncomputable def akltSpin2PEPS : Tensor (torusGraph width height) 5 :=
  torusSiteTensor akltSpin2SiteTensor
/-- Sitewise \(V^{\otimes |V|}\) maps `akltSpin2PEPS` isometrically onto `akltPEPS`. -/
theorem sitewiseSpinTwoIsometry_mulVec_akltSpin2PEPS : sitewiseSpinTwoIsometry width height *ᵥ
    stateCoeff (akltSpin2PEPS width height) = stateCoeff (akltPEPS width height) := by
  ext σ; simp only [mulVec, dotProduct, sitewiseSpinTwoIsometry, of_apply, akltSpin2PEPS, akltPEPS,
    stateCoeff_torusSiteTensor_eq_sum_edge, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => (sum_prod_mul_prod (fun v m => spinTwoIsometry
    (finFunctionFinEquiv.symm (σ v)) m) (fun v m => akltSpin2SiteTensor (η (torusUpEdge v))
      (η (torusRightEdge v)) (η (torusDownEdge v)) (η (torusLeftEdge v)) m)).trans
    (Finset.prod_congr rfl fun v _ => ?_)
  change (spinTwoIsometry * akltSpin2SiteMatrix) (finFunctionFinEquiv.symm (σ v))
    ![η (torusUpEdge v), η (torusRightEdge v), η (torusDownEdge v), η (torusLeftEdge v)] = _
  rw [akltSpin2SiteMatrix, ← Matrix.mul_assoc, spinTwoIsometry_mul_conjTranspose,
    ← Matrix.mul_assoc, symProjector_mul_self]; rfl
theorem sitewiseSpinTwoIsometry_conjTranspose_mulVec_akltPEPS : (sitewiseSpinTwoIsometry width
    height)ᴴ *ᵥ stateCoeff (akltPEPS width height) = stateCoeff (akltSpin2PEPS width height) := by
  rw [← sitewiseSpinTwoIsometry_mulVec_akltSpin2PEPS, mulVec_mulVec,
    sitewiseSpinTwoIsometry_conjTranspose_mul_self, one_mulVec]
theorem akltSpin2PEPS_inner_eq : star (stateCoeff (akltPEPS width height)) ⬝ᵥ
    stateCoeff (akltPEPS width height) = star (stateCoeff (akltSpin2PEPS width height)) ⬝ᵥ
      stateCoeff (akltSpin2PEPS width height) := by
  rw [← sitewiseSpinTwoIsometry_mulVec_akltSpin2PEPS, sitewiseSpinTwoIsometry_inner]
theorem akltSpin2PEPS_normSq_eq : ∑ σ, Complex.normSq (stateCoeff (akltPEPS width height) σ) =
    ∑ τ, Complex.normSq (stateCoeff (akltSpin2PEPS width height) τ) := by
  rw [← dotProduct_star_self_re, ← dotProduct_star_self_re, akltSpin2PEPS_inner_eq]
end
end TorusEmbedding

/-! ### Irreducible five-dimensional spin-2 `SU(2)` representation and generators -/
private theorem legKronecker_conjTranspose (M : Fin 4 → M2) :
    (legKronecker M)ᴴ = legKronecker fun k => (M k)ᴴ := by ext i j; simp [legKronecker]
/-- Compressed action \(D^{(2)}(U) = V^\dagger U^{\otimes 4} V\) and unitary homomorphism
`spinTwoRep : SU(2) →* U(5)`. -/
noncomputable def spinTwoRepMatrix (U : M2) : M5 :=
  spinTwoIsometryᴴ * legKronecker (fun _ => U) * spinTwoIsometry
private theorem spinTwoRepMatrix_one : spinTwoRepMatrix 1 = 1 := by
  rw [spinTwoRepMatrix, legKronecker_one, Matrix.mul_one, spinTwoIsometry_conjTranspose_mul_self]
theorem spinTwoRepMatrix_mul (U W : M2) :
    spinTwoRepMatrix (U * W) = spinTwoRepMatrix U * spinTwoRepMatrix W := by
  rw [spinTwoRepMatrix, ← legKronecker_mul, ← spinTwoIsometry_conjTranspose_mul_symProjector]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc symProjector, symProjector_mul_legKronecker,
    ← spinTwoIsometry_mul_conjTranspose, spinTwoRepMatrix, spinTwoRepMatrix]
  simp only [Matrix.mul_assoc]
theorem spinTwoRepMatrix_conjTranspose (U : M2) : (spinTwoRepMatrix U)ᴴ = spinTwoRepMatrix Uᴴ := by
  simp only [spinTwoRepMatrix, conjTranspose_mul, conjTranspose_conjTranspose,
    legKronecker_conjTranspose, Matrix.mul_assoc]
noncomputable def spinTwoRep : SU2 →* Matrix.unitaryGroup (Fin 5) ℂ where
  toFun U := ⟨spinTwoRepMatrix U.val, Matrix.mem_unitaryGroup_iff'.mpr <| by
    rw [star_eq_conjTranspose, spinTwoRepMatrix_conjTranspose, ← spinTwoRepMatrix_mul,
      ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.property.1, spinTwoRepMatrix_one]⟩
  map_one' := Subtype.ext (by exact spinTwoRepMatrix_one)
  map_mul' U W := Subtype.ext (spinTwoRepMatrix_mul U.val W.val)
/-- `SU(2)` intertwining: \(D^{(2)}(U) A^{(2)} = A^{(2)} (U \otimes U \otimes \bar U \otimes
\bar U)\). -/
theorem akltSpin2SiteMatrix_su2_covariant (U : SU2) : (spinTwoRep U : M5) * akltSpin2SiteMatrix =
    akltSpin2SiteMatrix * legKronecker ![U.val, U.val, U.val.map star, U.val.map star] := by
  change spinTwoRepMatrix U.val * akltSpin2SiteMatrix = _
  rw [spinTwoRepMatrix, akltSpin2SiteMatrix, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc spinTwoIsometry, spinTwoIsometry_mul_conjTranspose,
    ← Matrix.mul_assoc symProjector, symProjector_mul_self, akltSiteTensor_covariant,
    show (adjugate U.val)ᵀ = U.val.map star by
      rw [adjugate_eq_star_of_mem_specialUnitaryGroup U.property,
        star_eq_conjTranspose, conjTranspose, transpose_map, transpose_transpose]]
  simp only [Matrix.mul_assoc]
/-- Diagonal subgroup \(\operatorname{diag}(e^{i\theta}, e^{-i\theta}) \in \mathrm{SU}(2)\). -/
noncomputable def su2Diag (θ : ℝ) : SU2 :=
  ⟨Matrix.diagonal ![Complex.exp (Complex.I * θ), Complex.exp (-(Complex.I * θ))],
    ⟨Matrix.mem_unitaryGroup_iff'.mpr (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, ← Complex.exp_conj,
        ← Complex.exp_add]), by simp [Matrix.det_diagonal, Fin.prod_univ_two, ← Complex.exp_add]⟩⟩
private theorem conj_diagonal_of_legWeight (g : Fin 5 → ℂ) :
    spinTwoIsometryᴴ * Matrix.diagonal (fun s => g ⟨legWeight s, legWeight_lt_five s⟩) *
        spinTwoIsometry = Matrix.diagonal g := by
  ext m n; rw [Matrix.mul_apply, diagonal_apply]
  trans g m * ∑ s, spinTwoIsometryᴴ m s * spinTwoIsometry s n
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by
      rw [Matrix.mul_diagonal, spinTwoIsometry, weightIsometry_conjTranspose_apply, weightIsometry,
        of_apply]; by_cases hs : legWeight s = m.val
      · rw [ite_eq_left hs, show (⟨legWeight s, legWeight_lt_five s⟩ : Fin 5) = m from Fin.ext hs]
        ring
      · simp [hs]
  · have hvv := congrFun (congrFun spinTwoIsometry_conjTranspose_mul_self m) n
    rw [Matrix.mul_apply, Matrix.one_apply] at hvv; rw [hvv]; by_cases hmn : m = n <;> simp [hmn]
/-- Diagonal action \(D^{(2)}(\operatorname{diag}(a, b))\) and maximal-torus weights. -/
theorem spinTwoRepMatrix_diagonal (a b : ℂ) : spinTwoRepMatrix (Matrix.diagonal ![a, b]) =
    Matrix.diagonal fun m : Fin 5 => a ^ (4 - m.val) * b ^ m.val := by
  rw [spinTwoRepMatrix, show legKronecker (fun _ => Matrix.diagonal ![a, b]) =
      Matrix.diagonal fun s : Leg4 => a ^ (4 - legWeight s) * b ^ legWeight s by
    ext s t; simp only [legKronecker, of_apply, diagonal_apply]; by_cases hst : s = t
    · subst hst; simp only [ite_true]; simp_rw [show ∀ k : Fin 4, (![a, b] (s k)) =
        if s k = 1 then b else a from fun k => by generalize s k = x; fin_cases x <;> simp]
      rw [prod_fin4_ite, mul_comm]
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hst
      rw [ite_eq_right hst, Finset.prod_eq_zero (Finset.mem_univ k) (by rw [ite_eq_right hk])]]
  exact conj_diagonal_of_legWeight (fun m : Fin 5 => a ^ (4 - m.val) * b ^ m.val)
theorem spinTwoRep_su2Diag (θ : ℝ) : (spinTwoRep (su2Diag θ) : M5) = Matrix.diagonal
    ![Complex.exp (4 * Complex.I * θ), Complex.exp (2 * Complex.I * θ), 1,
      Complex.exp (-2 * Complex.I * θ), Complex.exp (-4 * Complex.I * θ)] := by
  change spinTwoRepMatrix (su2Diag θ).val = _; rw [su2Diag, spinTwoRepMatrix_diagonal]
  congr 1; ext m; fin_cases m <;> simp [← Complex.exp_natCast_mul, ← Complex.exp_add] <;> ring_nf
/-- Collective four-qubit operator and spin-2 generators \(S_z, S_+, S_-, S_x, S_y\). -/
def fourQubitSum (X : M2) : Matrix Leg4 Leg4 ℂ :=
  ∑ k : Fin 4, legKronecker (Function.update (fun _ => 1) k X)
noncomputable def spinTwoGen (X : M2) : M5 := spinTwoIsometryᴴ * fourQubitSum X * spinTwoIsometry
noncomputable def spinTwoSz : M5 := spinTwoGen ((1 / 2 : ℂ) • !![1, 0; 0, -1])
noncomputable def spinTwoSPlus : M5 := spinTwoGen !![0, 1; 0, 0]
noncomputable def spinTwoSMinus : M5 := spinTwoGen !![0, 0; 1, 0]
noncomputable def spinTwoSx : M5 := (1 / 2 : ℂ) • (spinTwoSPlus + spinTwoSMinus)
noncomputable def spinTwoSy : M5 := (-(Complex.I / 2)) • (spinTwoSPlus - spinTwoSMinus)
private theorem legKronecker_update_apply (k : Fin 4) (X : M2) (i j : Leg4) :
    legKronecker (Function.update (fun _ => 1) k X) i j =
      if ∀ r, r ≠ k → i r = j r then X (i k) (j k) else 0 := by
  simp only [legKronecker, of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
  by_cases h : ∀ r, r ≠ k → i r = j r
  · rw [ite_eq_left h, Finset.prod_eq_one fun r hr => by rw [Function.update_of_ne
      (Finset.ne_of_mem_erase hr), h r (Finset.ne_of_mem_erase hr), one_apply_eq], mul_one]
  · obtain ⟨r, hr⟩ := Classical.not_forall.mp h; obtain ⟨hrk, hne⟩ := Classical.not_imp.mp hr
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrk, Finset.mem_univ r⟩)
      (by rw [Function.update_of_ne hrk, one_apply_ne hne]), mul_zero]
/-- Explicit matrix forms of \(S_z\), \(S_+\), and \(S_- = S_+^\dagger\). -/
theorem spinTwoSz_eq_diagonal : spinTwoSz = Matrix.diagonal ![2, 1, 0, -1, -2] := by
  rw [spinTwoSz, spinTwoGen, show fourQubitSum ((1 / 2 : ℂ) • !![1, 0; 0, -1]) =
      Matrix.diagonal fun s : Leg4 => (2 : ℂ) - (legWeight s : ℂ) by
    ext s t; simp only [fourQubitSum, Matrix.sum_apply, legKronecker_update_apply, diagonal_apply]
    by_cases hst : s = t
    · subst hst; simp only [ite_true, implies_true]
      simp_rw [show ∀ k : Fin 4, ((1 / 2 : ℂ) • !![1, 0; 0, -1]) (s k) (s k) = (1 / 2 : ℂ) -
        if s k = 1 then 1 else 0 from fun k => match s k with
          | ⟨0, _⟩ => by simp | ⟨1, _⟩ => by norm_num]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, legWeight, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; norm_num
    · rw [ite_eq_right hst]; exact Finset.sum_eq_zero fun k _ => by
        split_ifs with h
        · have hne : s k ≠ t k := fun hk => hst (funext fun r => if hr : r = k then hr ▸ hk
            else h r hr)
          generalize s k = a at hne; generalize t k = b at hne; fin_cases a <;> fin_cases b <;>
            simp_all
        · rfl]
  refine (conj_diagonal_of_legWeight (fun m : Fin 5 => (2 : ℂ) - m.val)).trans ?_
  congr 1; ext m; fin_cases m <;> simp <;> norm_num
theorem spinTwoSPlus_apply (m n : Fin 5) : spinTwoSPlus m n = if m.val + 1 = n.val then
    (Real.sqrt (((m.val + 1) * (4 - m.val) : ℕ) : ℝ) : ℂ) else 0 := by
  have hcnt : ∀ i j : Fin 5, (∑ k : Fin 4, ∑ s : Leg4, if legWeight s = i.val ∧ s k = 0 ∧
      legWeight (Function.update s k 1) = j.val then (1 : ℕ) else 0) =
      if i.val + 1 = j.val then Nat.choose 4 i.val * (4 - i.val) else 0 := by decide +kernel
  have hrel : ∀ i j : Fin 5, i.val + 1 = j.val →
      Nat.choose 4 i.val * (4 - i.val) = Nat.choose 4 j.val * (i.val + 1) := by decide +kernel
  have hrow : ∀ s, (fourQubitSum !![0, 1; 0, 0] * spinTwoIsometry) s n =
      ∑ k : Fin 4, if s k = 0 then spinTwoIsometry (Function.update s k 1) n else 0 := fun s => by
    rw [Matrix.mul_apply]; simp_rw [fourQubitSum, Matrix.sum_apply, legKronecker_update_apply,
      Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (Function.update s k 1) (fun t _ ht => by
      split_ifs with h
      · have hne : t k ≠ 1 := fun h1 => ht (funext fun r => if hr : r = k then
          by subst hr; simp [h1] else by rw [Function.update_of_ne hr, h r hr])
        rw [show t k = 0 by omega]; generalize s k = a; fin_cases a <;> simp
      · rw [zero_mul]) (by simp),
      ite_eq_left (fun r hr => (Function.update_of_ne hr _ _).symm), Function.update_self]
    generalize s k = a; fin_cases a <;> simp
  rw [spinTwoSPlus, spinTwoGen, Matrix.mul_assoc, Matrix.mul_apply]; simp_rw [hrow, Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [spinTwoIsometry, weightIsometry_conjTranspose_apply,
    weightIsometry, of_apply]
  set cm : ℂ := (Real.sqrt (Nat.choose 4 m.val : ℝ) : ℂ)⁻¹
  set cn : ℂ := (Real.sqrt (Nat.choose 4 n.val : ℝ) : ℂ)⁻¹
  simp_rw [show ∀ (k : Fin 4) (s : Leg4), (if legWeight s = m.val then cm else 0) *
      (if s k = 0 then if legWeight (Function.update s k 1) = n.val then cn else 0 else 0) =
      cm * ((if legWeight s = m.val ∧ s k = 0 ∧ legWeight (Function.update s k 1) = n.val then
        (1 : ℕ) else 0 : ℕ) : ℂ) * cn from fun k s => by
      by_cases h1 : legWeight s = m.val <;> by_cases h2 : s k = 0 <;>
        by_cases h3 : legWeight (Function.update s k 1) = n.val <;> simp [h1, h2, h3],
    ← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum, hcnt]
  by_cases hmn : m.val + 1 = n.val
  · rw [ite_eq_left hmn, ite_eq_left hmn]; dsimp only [cm, cn]; norm_cast
    have hc : ∀ k : Fin 5, (Nat.choose 4 k.val : ℝ) ≠ 0 :=
      fun k => Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)).ne'
    refine ((Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr ?_).symm
    symm; rw [← sq, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul, sq]
    nth_rw 1 [show (Nat.choose 4 m.val : ℝ) * (4 - m.val : ℕ) = (Nat.choose 4 n.val : ℝ) *
      (m.val + 1 : ℕ) by exact_mod_cast hrel m n hmn]; push_cast; field_simp [hc m, hc n]
  · simp [hmn]
theorem spinTwoSMinus_eq_conjTranspose : spinTwoSMinus = spinTwoSPlusᴴ := by
  simp only [spinTwoSPlus, spinTwoSMinus, spinTwoGen, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc, show (fourQubitSum !![0, 1; 0, 0])ᴴ =
      fourQubitSum !![0, 0; 1, 0] by
    rw [fourQubitSum, fourQubitSum, conjTranspose_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [legKronecker_conjTranspose]; congr 1; funext r; by_cases hr : r = k
    · subst hr; simp only [Function.update_self]; ext a b; fin_cases a <;> fin_cases b <;> simp
    · simp [hr]]
theorem spinTwoSMinus_apply (m n : Fin 5) : spinTwoSMinus m n = if n.val + 1 = m.val then
    (Real.sqrt (((n.val + 1) * (4 - n.val) : ℕ) : ℝ) : ℂ) else 0 := by
  rw [spinTwoSMinus_eq_conjTranspose, conjTranspose_apply, spinTwoSPlus_apply]
  split_ifs <;> simp [Complex.conj_ofReal]
private theorem spinTwo_pm_mp : spinTwoSPlus * spinTwoSMinus = Matrix.diagonal ![4, 6, 6, 4, 0] ∧
    spinTwoSMinus * spinTwoSPlus = Matrix.diagonal ![0, 4, 6, 6, 4] := by
  have hsq : ∀ c : ℝ, 0 ≤ c → (Real.sqrt c : ℂ) * Real.sqrt c = c := fun c hc => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  have h6 := hsq 6 (by norm_num); have h4 := hsq 4 (by norm_num)
  constructor
  · ext m n; rw [Matrix.mul_apply, diagonal_apply]
    simp only [spinTwoSPlus_apply, spinTwoSMinus_apply]; by_cases hmn : m = n
    · subst hmn; fin_cases m <;> simp only [Fin.sum_univ_five] <;> norm_num [h6, h4]
    · rw [ite_eq_right hmn]; exact Finset.sum_eq_zero fun k _ => by
        by_cases h1 : m.val + 1 = k.val
        · rw [ite_eq_right fun h2 : n.val + 1 = k.val => hmn (Fin.ext (by omega)), mul_zero]
        · rw [ite_eq_right h1, zero_mul]
  · ext m n; rw [Matrix.mul_apply, diagonal_apply]
    simp only [spinTwoSPlus_apply, spinTwoSMinus_apply]; by_cases hmn : m = n
    · subst hmn; fin_cases m <;> simp only [Fin.sum_univ_five] <;> norm_num [h6, h4]
    · rw [ite_eq_right hmn]; exact Finset.sum_eq_zero fun k _ => by
        by_cases h1 : k.val + 1 = m.val
        · rw [ite_eq_right fun h2 : k.val + 1 = n.val => hmn (Fin.ext (by omega)), mul_zero]
        · rw [ite_eq_right h1, zero_mul]
private theorem spinTwoSz_eq_diagonal_sub : spinTwoSz = Matrix.diagonal fun m : Fin 5 =>
    (2 : ℂ) - m.val := by
  rw [spinTwoSz_eq_diagonal]; congr 1; ext m; fin_cases m <;> simp <;> norm_num
/-- Commutation relations \([S_z, S_\pm] = \pm S_\pm\), \([S_+, S_-] = 2 S_z\), and Casimir
\(S_x^2 + S_y^2 + S_z^2 = 6 I_5 = 2(2 + 1) I_5\). -/
theorem spinTwo_comm_sz_sPlus : spinTwoSz * spinTwoSPlus - spinTwoSPlus * spinTwoSz =
    spinTwoSPlus := by
  ext m n
  rw [spinTwoSz_eq_diagonal_sub, Matrix.sub_apply, diagonal_mul, mul_diagonal, spinTwoSPlus_apply]
  split_ifs with h
  · rw [← h]; push_cast; ring
  · ring
theorem spinTwo_comm_sz_sMinus : spinTwoSz * spinTwoSMinus - spinTwoSMinus * spinTwoSz =
    -spinTwoSMinus := by
  ext m n
  rw [spinTwoSz_eq_diagonal_sub, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.neg_apply,
    spinTwoSMinus_apply]
  split_ifs with h
  · rw [← h]; push_cast; ring
  · ring
theorem spinTwo_comm_sPlus_sMinus : spinTwoSPlus * spinTwoSMinus - spinTwoSMinus * spinTwoSPlus =
    (2 : ℂ) • spinTwoSz := by
  rw [spinTwo_pm_mp.1, spinTwo_pm_mp.2, spinTwoSz_eq_diagonal, diagonal_sub, ← diagonal_smul]
  congr 1; ext m; fin_cases m <;> simp <;> norm_num
theorem spinTwo_casimir : spinTwoSx * spinTwoSx + spinTwoSy * spinTwoSy + spinTwoSz * spinTwoSz =
    (6 : ℂ) • (1 : M5) := by
  rw [show spinTwoSx * spinTwoSx + spinTwoSy * spinTwoSy = (1 / 2 : ℂ) •
      (spinTwoSPlus * spinTwoSMinus + spinTwoSMinus * spinTwoSPlus) by
    rw [spinTwoSx, spinTwoSy]; ext m n; simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring_nf; simp [Complex.I_sq]; ring,
    spinTwo_pm_mp.1, spinTwo_pm_mp.2, spinTwoSz_eq_diagonal, diagonal_mul_diagonal, diagonal_add,
    ← diagonal_smul, diagonal_add, smul_one_eq_diagonal]
  congr 1; ext m; fin_cases m <;> simp <;> norm_num
private theorem spinTwoRepMatrix_zero_ne_zero {U : M2} (h0 : U 0 0 ≠ 0) (h1 : U 0 1 ≠ 0)
    (m : Fin 5) : spinTwoRepMatrix U 0 m ≠ 0 := by
  have hz : ∀ s : Leg4, legWeight s = 0 ↔ s = 0 := by decide +kernel
  have hrow : ∀ t, (spinTwoIsometryᴴ * legKronecker (fun _ => U)) 0 t =
      U 0 1 ^ legWeight t * U 0 0 ^ (4 - legWeight t) := fun t => by
    rw [Matrix.mul_apply]
    simp_rw [spinTwoIsometry, weightIsometry_conjTranspose_apply, weightIsometry,
      of_apply, Fin.val_zero, hz]
    rw [Finset.sum_eq_single (0 : Leg4) (fun _ _ hs => by simp [hs]) (by simp)]
    simp only [ite_true, Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
      inv_one, one_mul, legKronecker, of_apply, Pi.zero_apply]
    simp_rw [show ∀ k : Fin 4, U 0 (t k) = if t k = 1 then U 0 1 else U 0 0 from fun k => by
      generalize t k = x; fin_cases x <;> simp]; exact prod_fin4_ite t (U 0 0) (U 0 1)
  rw [spinTwoRepMatrix, Matrix.mul_apply]; simp_rw [hrow, spinTwoIsometry, weightIsometry, of_apply,
    mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2], Finset.sum_const,
    nsmul_eq_mul, card_legWeight_eq]
  have hc : (0 : ℝ) < Nat.choose 4 m.val := Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp
    m.isLt))
  exact mul_ne_zero (by exact_mod_cast hc.ne') (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1)
    (pow_ne_zero _ h0)) (inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hc).ne')))
/-- Irreducibility of \(D^{(2)}\): every nonzero `SU(2)`-invariant subspace is \(\mathbb C^5\). -/
theorem spinTwoRep_irreducible (W : Submodule ℂ (Fin 5 → ℂ))
    (hW : ∀ U : SU2, ∀ v ∈ W, (spinTwoRep U : M5) *ᵥ v ∈ W) (hne : W ≠ ⊥) : W = ⊤ := by
  let z : ℂ := 3 / 5 + 4 / 5 * Complex.I; let cz : ℂ := 3 / 5 - 4 / 5 * Complex.I
  let ud : SU2 := ⟨Matrix.diagonal ![z, cz], ⟨Matrix.mem_unitaryGroup_iff'.mpr (by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
      star_eq_conjTranspose, z, cz, Complex.ext_iff] <;> norm_num),
    by simp [Matrix.det_diagonal, Fin.prod_univ_two, z, cz, Complex.ext_iff]; norm_num⟩⟩
  let lam : Fin 5 → ℂ := ![-527 / 625 - 336 / 625 * Complex.I, -7 / 25 + 24 / 25 * Complex.I, 1,
    -7 / 25 - 24 / 25 * Complex.I, -527 / 625 + 336 / 625 * Complex.I]
  have hlam : (fun m : Fin 5 => z ^ (4 - m.val) * cz ^ m.val) = lam := by
    ext m; fin_cases m <;> simp [lam, z, cz, pow_succ, Complex.ext_iff] <;> norm_num
  have hT (w) (hw : w ∈ W) : (fun m => lam m * w m) ∈ W :=
    (show (spinTwoRep ud : M5) *ᵥ w = fun m => lam m * w m by
      change spinTwoRepMatrix (Matrix.diagonal ![z, cz]) *ᵥ w = _; rw [spinTwoRepMatrix_diagonal,
        hlam]; exact funext fun m => mulVec_diagonal _ _ m) ▸ hW ud w hw
  let im₀ : Fin 5 → ℤ := ![-336, 600, 0, -600, 336]
  have him (i : Fin 5) : (lam i).im * 625 = im₀ i := by
    fin_cases i <;> norm_num [lam, im₀]
  have hlam_inj : ∀ i j : Fin 5, i ≠ j → lam i ≠ lam j := fun i j hij hEq => hij
    ((by decide : Function.Injective im₀) (Int.cast_injective
      ((him i).symm.trans ((congrArg (fun x => x.im * 625) hEq).trans (him j)))))
  have hsingle {w : Fin 5 → ℂ} (hw : w ∈ W) (m₀) (hm₀ : w m₀ ≠ 0) : Pi.single m₀ (1 : ℂ) ∈ W := by
    let p (S : Finset (Fin 5)) : Fin 5 → ℂ := fun m => (∏ j ∈ S, (lam m - lam j)) * w m
    have hprod (S) : p S ∈ W := Finset.induction_on S (by simpa [p] using hw) fun a S ha ih =>
      (show (fun m => lam m * p S m) - lam a • p S = p (insert a S) from funext fun m => by
        simp [p, Finset.prod_insert ha]; ring) ▸ W.sub_mem (hT _ ih) (W.smul_mem _ ih)
    let S := Finset.univ.erase m₀
    exact (show (p S m₀)⁻¹ • p S = Pi.single m₀ (1 : ℂ) by
      ext m; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]; by_cases hm : m = m₀
      · subst hm; rw [ite_eq_left rfl, inv_mul_cancel₀ (mul_ne_zero (Finset.prod_ne_zero_iff.mpr
          fun j hj => sub_ne_zero.mpr (hlam_inj m j (Finset.ne_of_mem_erase hj).symm)) hm₀)]
      · rw [ite_eq_right hm, show p S m = 0 from mul_eq_zero_of_left (Finset.prod_eq_zero
          (f := fun j => lam m - lam j) (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
          (sub_self _)) _, mul_zero]) ▸ W.smul_mem _ (hprod S)
  let cx : SU2 := ⟨!![(3 / 5 : ℂ), -(4 / 5); (4 / 5), (3 / 5)], ⟨Matrix.mem_unitaryGroup_iff'.mpr
    (by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
      star_eq_conjTranspose, map_ofNat] <;> norm_num), by simp [Matrix.det_fin_two_of]; norm_num⟩⟩
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have he0 : Pi.single (0 : Fin 5) (1 : ℂ) ∈ W :=
    let ⟨m₀, hm₀⟩ := Function.ne_iff.mp hv0
    hsingle (hW cx _ (hsingle hvW m₀ hm₀)) 0 (by
      rw [mulVec_single_one, col_apply]
      exact spinTwoRepMatrix_zero_ne_zero (by norm_num [cx]) (by norm_num [cx]) m₀)
  have hall (m : Fin 5) : Pi.single m (1 : ℂ) ∈ W := hsingle (hW cx _ he0) m (by
    rw [mulVec_single_one, col_apply]; change spinTwoRepMatrix cx.val m 0 ≠ 0
    have hne' := spinTwoRepMatrix_zero_ne_zero (U := cx.valᴴ)
      (by simp [cx, conjTranspose_apply]) (by simp [cx, conjTranspose_apply]) m
    rw [← spinTwoRepMatrix_conjTranspose, conjTranspose_apply] at hne'; exact star_ne_zero.mp hne')
  exact eq_top_iff.mpr fun w _ => (show w = ∑ m : Fin 5, w m • Pi.single m (1 : ℂ) by
    ext k; simp [Pi.single_apply]) ▸ Submodule.sum_mem W fun m _ => W.smul_mem (w m) (hall m)

/-! ### Eight-qubit symmetric projector and spin-4 two-site bond projector -/

/-- The eight virtual spins of two neighbouring sites. -/
abbrev PairLegs := Leg4 × Leg4
private def kron8 (U : M2) : Matrix PairLegs PairLegs ℂ :=
  legKronecker (fun _ => U) ⊗ₖ legKronecker (fun _ => U)
/-- Eight-qubit Hamming weight, weight-class cardinality, and symmetric projector
\(\bigl(\Pi_{\mathrm{sym}}^{(8)}\bigr)_{p, q} = \binom{8}{|p|}^{-1} \delta_{|p|, |q|}\). -/
def pairWeight (p : Leg4 × Leg4) : ℕ := legWeight p.1 + legWeight p.2
private theorem pairWeight_lt_nine (p : PairLegs) : pairWeight p < 9 := by
  have := legWeight_lt_five p.1; have := legWeight_lt_five p.2; rw [pairWeight]; omega
theorem card_pairWeight_eq (k : Fin 9) : (Finset.univ.filter fun p : Leg4 × Leg4 =>
    pairWeight p = k.val).card = Nat.choose 8 k.val := by revert k; decide +kernel
noncomputable def symProjectorEight : Matrix PairLegs PairLegs ℂ := Matrix.of fun p q =>
  if pairWeight p = pairWeight q then (Nat.choose 8 (pairWeight q) : ℂ)⁻¹ else 0
private theorem symProjectorEight_eq_weightIsometry : symProjectorEight =
    weightIsometry 8 pairWeight * (weightIsometry 8 pairWeight)ᴴ :=
  (weightIsometry_mul_conjTranspose 8 pairWeight pairWeight_lt_nine).symm
theorem symProjectorEight_conjTranspose : symProjectorEightᴴ = symProjectorEight := by
  rw [symProjectorEight_eq_weightIsometry, conjTranspose_mul, conjTranspose_conjTranspose]
theorem symProjectorEight_mul_self : symProjectorEight * symProjectorEight = symProjectorEight := by
  rw [symProjectorEight_eq_weightIsometry, Matrix.mul_assoc, ← Matrix.mul_assoc
    (weightIsometry 8 pairWeight)ᴴ, weightIsometry_conjTranspose_mul_self 8 pairWeight
    card_pairWeight_eq, Matrix.one_mul]
theorem trace_symProjectorEight : symProjectorEight.trace = 9 := by
  rw [symProjectorEight_eq_weightIsometry, Matrix.trace_mul_comm,
    weightIsometry_conjTranspose_mul_self 8 pairWeight card_pairWeight_eq, Matrix.trace_one,
    Fintype.card_fin]; norm_num
theorem kronecker_mul_symProjectorEight :
    (symProjector ⊗ₖ symProjector) * symProjectorEight = symProjectorEight := by
  have hsum4 : ∀ s : Leg4, (∑ r, symProjector s r) = 1 := fun s => by
    let m : Fin 5 := ⟨legWeight s, legWeight_lt_five s⟩
    simp_rw [symProjector_apply, one_div]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_congr rfl fun r hr => by rw [← (Finset.mem_filter.mp hr).2], Finset.sum_const,
      nsmul_eq_mul, Finset.filter_congr fun _ _ => eq_comm, card_legWeight_eq m]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp m.isLt)).ne')
  ext ⟨s₁, s₂⟩ ⟨t₁, t₂⟩
  simp only [Matrix.mul_apply, kronecker_apply, symProjectorEight, of_apply, Fintype.sum_prod_type]
  let c8 := if pairWeight (s₁, s₂) = pairWeight (t₁, t₂) then
    (Nat.choose 8 (pairWeight (t₁, t₂)) : ℂ)⁻¹ else 0
  rw [Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => show _ =
      symProjector s₁ r₁ * symProjector s₂ r₂ * c8 by
    simp only [symProjector_apply, c8]
    by_cases h1 : legWeight s₁ = legWeight r₁ <;> by_cases h2 : legWeight s₂ = legWeight r₂
    · rw [ite_eq_left h1, ite_eq_left h2, show pairWeight (r₁, r₂) = pairWeight (s₁, s₂) by
        simp [pairWeight, ← h1, ← h2]]
    all_goals simp_all, Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm]
  simp_rw [← Finset.mul_sum, hsum4, mul_one]; rw [← Finset.sum_mul, hsum4, one_mul]
theorem symProjectorEight_mul_kronecker :
    symProjectorEight * (symProjector ⊗ₖ symProjector) = symProjectorEight := by
  simpa only [conjTranspose_mul, conjTranspose_kronecker, symProjector_conjTranspose,
    symProjectorEight_conjTranspose] using
      congrArg Matrix.conjTranspose kronecker_mul_symProjectorEight
section
open Polynomial
private noncomputable def legPoly (U : M2) (a : Fin 2) : Polynomial ℂ := C (U a 0) + C (U a 1) * X
private theorem legPoly_eq (U : M2) (s : Leg4) : (∑ t : Leg4, C (legKronecker (fun _ => U) s t) *
    X ^ legWeight t) = legPoly U 1 ^ legWeight s * legPoly U 0 ^ (4 - legWeight s) := by
  have hw (t : Leg4) : legWeight t = ∑ j : Fin 4, (t j).val := by
    simp only [legWeight, Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => by generalize t j = x; fin_cases x <;> simp
  trans ∏ j : Fin 4, ∑ b : Fin 2, C (U (s j) b) * X ^ b.val
  · rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun t _ => by
      rw [legKronecker, of_apply, map_prod, hw t, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
  · rw [Finset.prod_congr rfl fun j _ => show _ = if s j = 1 then legPoly U 1 else legPoly U 0 by
      rw [Fin.sum_univ_two]; generalize s j = x; fin_cases x <;> simp [legPoly], prod_fin4_ite]
/-- \(\Pi_{\mathrm{sym}}^{(8)}\) commutes with \(U^{\otimes 4} \otimes U^{\otimes 4}\). -/
theorem symProjectorEight_mul_legKronecker (U : M2) :
    symProjectorEight * (legKronecker (fun _ => U) ⊗ₖ legKronecker (fun _ => U)) =
      (legKronecker (fun _ => U) ⊗ₖ legKronecker (fun _ => U)) * symProjectorEight := by
  let W (k : ℕ) := Finset.univ.filter fun r : PairLegs => pairWeight r = k
  let c8 (k : ℕ) : ℂ := (Nat.choose 8 k : ℂ)⁻¹
  have h8 (V : M2) (q₁ q₂ : Leg4) (k : ℕ) : ∑ r ∈ W k, kron8 V (q₁, q₂) r =
      (legPoly V 1 ^ pairWeight (q₁, q₂) * legPoly V 0 ^ (8 - pairWeight (q₁, q₂))).coeff k := by
    have ha := legWeight_lt_five q₁; have hb := legWeight_lt_five q₂
    rw [← show (∑ r : PairLegs, C (kron8 V (q₁, q₂) r) * X ^ pairWeight r) =
        legPoly V 1 ^ pairWeight (q₁, q₂) * legPoly V 0 ^ (8 - pairWeight (q₁, q₂)) by
      rw [show (∑ r : PairLegs, C (kron8 V (q₁, q₂) r) * X ^ pairWeight r) =
          (∑ r₁, C (legKronecker (fun _ => V) q₁ r₁) * X ^ legWeight r₁) *
          (∑ r₂, C (legKronecker (fun _ => V) q₂ r₂) * X ^ legWeight r₂) by
        rw [Fintype.sum_prod_type, Finset.sum_mul]; refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r₂ _ => by
          rw [kron8, kronecker_apply, map_mul, pairWeight, pow_add]; ring,
        legPoly_eq, legPoly_eq, show 8 - pairWeight (q₁, q₂) = (4 - legWeight q₁) +
          (4 - legWeight q₂) by dsimp only [pairWeight]; omega, pairWeight, pow_add, pow_add]; ring,
      ← lcoeff_apply, map_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun r _ => by
      rw [lcoeff_apply, coeff_C_mul_X_pow]; by_cases h : pairWeight r = k <;> simp [h, Ne.symm]
  have hrow (V : M2) (k l : Fin 9) (q : PairLegs) (hq : pairWeight q = k.val) :
      ∑ p' ∈ W k.val, ∑ r ∈ W l.val, kron8 V p' r = (Nat.choose 8 k.val : ℂ) *
        ∑ r ∈ W l.val, kron8 V q r := by
    rw [Finset.sum_congr rfl fun p' hp' => show _ = ∑ r ∈ W l.val, kron8 V q r by
      rw [h8, h8, (Finset.mem_filter.mp hp').2, hq], Finset.sum_const, nsmul_eq_mul,
      card_pairWeight_eq k]
  have htr (a b : PairLegs) : kron8 U a b = kron8 Uᵀ b a := by simp [kron8, legKronecker]
  change symProjectorEight * kron8 U = kron8 U * symProjectorEight
  ext p q; simp only [Matrix.mul_apply, symProjectorEight, of_apply]
  let a : Fin 9 := ⟨pairWeight p, pairWeight_lt_nine p⟩
  let b : Fin 9 := ⟨pairWeight q, pairWeight_lt_nine q⟩
  have hfilt (k : Fin 9) (f : PairLegs → ℂ) : (∑ r, (if pairWeight r = k.val then c8 k.val else 0) *
      f r) = c8 k.val * ∑ r ∈ W k.val, f r := by
    rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun r _ => by by_cases hr : pairWeight r = k.val <;> simp [hr]
  rw [Finset.sum_congr rfl fun r _ => show _ = (if pairWeight r = a.val then c8 a.val else 0) *
        kron8 U r q from if hr : pairWeight r = a.val then by rw [ite_eq_left hr.symm,
          ite_eq_left hr, hr] else by rw [ite_eq_right (Ne.symm hr), ite_eq_right hr],
    Finset.sum_congr rfl fun r _ => mul_comm (kron8 U p r) _, hfilt a, hfilt b]
  have hc (k : Fin 9) : (Nat.choose 8 k.val : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)).ne'
  have h1 := hrow Uᵀ b a q rfl; simp_rw [← htr] at h1
  dsimp only [c8]; field_simp [hc a, hc b]; rw [mul_comm]
  exact h1.symm.trans (Finset.sum_comm.trans (hrow U a b p rfl))
end
/-- Source: Affleck–Kennedy–Lieb–Tasaki (1987, 1988); arXiv:2011.12127, Appendix A.
Two-site spin-4 projector \(P_{S=4} = (V \otimes V)^\dagger \Pi_{\mathrm{sym}}^{(8)}
(V \otimes V)\) on \(\mathbb C^5 \otimes \mathbb C^5\). -/
noncomputable def spinFourProjector : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ :=
  (spinTwoIsometry ⊗ₖ spinTwoIsometry)ᴴ * symProjectorEight * (spinTwoIsometry ⊗ₖ spinTwoIsometry)
theorem spinFourProjector_conjTranspose : spinFourProjectorᴴ = spinFourProjector := by
  simp only [spinFourProjector, conjTranspose_mul, conjTranspose_conjTranspose,
    symProjectorEight_conjTranspose, Matrix.mul_assoc]
theorem spinFourProjector_mul_self : spinFourProjector * spinFourProjector = spinFourProjector := by
  rw [spinFourProjector, conjTranspose_kronecker]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (spinTwoIsometry ⊗ₖ spinTwoIsometry), ← mul_kronecker_mul,
    spinTwoIsometry_mul_conjTranspose, ← Matrix.mul_assoc (symProjector ⊗ₖ symProjector),
    kronecker_mul_symProjectorEight, ← Matrix.mul_assoc symProjectorEight,
    symProjectorEight_mul_self]
theorem spinFourProjector_posSemidef : spinFourProjector.PosSemidef := by
  rw [← spinFourProjector_mul_self]; nth_rw 1 [← spinFourProjector_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _
theorem trace_spinFourProjector : spinFourProjector.trace = 9 := by
  rw [spinFourProjector, Matrix.trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_kronecker,
    ← mul_kronecker_mul, spinTwoIsometry_mul_conjTranspose, kronecker_mul_symProjectorEight,
    trace_symProjectorEight]
theorem finrank_range_spinFourProjector :
    Module.finrank ℂ (LinearMap.range spinFourProjector.mulVecLin) = 9 := by
  have htr := (LinearMap.IsIdempotentElem.isProj_range _ (show IsIdempotentElem
    spinFourProjector.mulVecLin by rw [IsIdempotentElem, Module.End.mul_eq_comp,
      ← Matrix.mulVecLin_mul, spinFourProjector_mul_self])).trace
  rw [Matrix.trace_mulVecLin_eq, trace_spinFourProjector] at htr
  exact_mod_cast htr.symm
private theorem isometry_apply (s : Fin 4 → Fin 2) (m : Fin 5) :
    spinTwoIsometry s m = if legWeight s = m.val then (√(Nat.choose 4 m : ℝ) : ℂ)⁻¹ else 0 := rfl

private theorem isometryConj_apply (s : Fin 4 → Fin 2) (m : Fin 5) :
    spinTwoIsometryᴴ m s = if legWeight s = m.val then (√(Nat.choose 4 m : ℝ) : ℂ)⁻¹ else 0 :=
  weightIsometry_conjTranspose_apply 4 legWeight m s

private theorem sqrt_choose_ne_zero (m : Fin 5) : (√(Nat.choose 4 m : ℝ) : ℂ) ≠ 0 := by
  simpa using (Nat.choose_pos (Nat.lt_succ_iff.mp m.isLt)).ne'

private theorem sum_isometry (m : Fin 5) : ∑ s, spinTwoIsometry s m = √(Nat.choose 4 m : ℝ) := by
  simp_rw [isometry_apply]
  rw [← Finset.sum_filter, Finset.sum_const, card_legWeight_eq, nsmul_eq_mul,
    mul_inv_eq_iff_eq_mul₀ (sqrt_choose_ne_zero m), ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- The spin-4 projector of two spins 2 is the highest-spin projector in the weight basis. -/
theorem spinFourProjector_eq_topSpinProjector : spinFourProjector = topSpinProjector 4 4 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  let c : ℂ := if i.val + j.val = k.val + l.val then (Nat.choose 8 (i + j) : ℂ)⁻¹ else 0
  have hterm (p q : (Fin 4 → Fin 2) × (Fin 4 → Fin 2)) :
      (spinTwoIsometry ⊗ₖ spinTwoIsometry)ᴴ (i, j) p * symProjectorEight p q *
        (spinTwoIsometry ⊗ₖ spinTwoIsometry) q (k, l) =
      c * ((spinTwoIsometry p.1 i * spinTwoIsometry p.2 j) *
        (spinTwoIsometry q.1 k * spinTwoIsometry q.2 l)) := by
    rw [conjTranspose_kronecker, kronecker_apply, kronecker_apply, isometryConj_apply,
      isometryConj_apply]
    simp only [isometry_apply, symProjectorEight, pairWeight, of_apply, c]
    by_cases h₁ : legWeight p.1 = i <;> by_cases h₂ : legWeight p.2 = j <;>
      by_cases h₃ : legWeight q.1 = k <;> by_cases h₄ : legWeight q.2 = l <;>
      simp only [h₁, h₂, h₃, h₄, ite_true, ite_false, mul_zero, zero_mul]
    split_ifs with h
    · rw [h]
      ring
    · ring
  rw [spinFourProjector, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul, hterm, ← Finset.mul_sum, ← Finset.sum_mul,
    Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, sum_isometry]
  simp only [topSpinProjector, of_apply, c]
  split_ifs
  · push_cast
    ring
  · ring

theorem spinFourProjector_su2_invariant (U : SU2) :
    ((spinTwoRep U : M5) ⊗ₖ (spinTwoRep U : M5)) * spinFourProjector =
      spinFourProjector * ((spinTwoRep U : M5) ⊗ₖ (spinTwoRep U : M5)) := by
  let V2 := spinTwoIsometry ⊗ₖ spinTwoIsometry
  rw [show ((spinTwoRep U : M5) ⊗ₖ (spinTwoRep U : M5)) = V2ᴴ * kron8 U.val * V2 by
      simp only [spinTwoRep, MonoidHom.coe_mk, OneHom.coe_mk, spinTwoRepMatrix, V2, kron8,
        conjTranspose_kronecker, ← mul_kronecker_mul], spinFourProjector]
  calc V2ᴴ * kron8 U.val * V2 * (V2ᴴ * symProjectorEight * V2) =
        V2ᴴ * (kron8 U.val * ((V2 * V2ᴴ) * symProjectorEight)) * V2 := by
          simp only [Matrix.mul_assoc]
    _ = V2ᴴ * ((symProjectorEight * (V2 * V2ᴴ)) * kron8 U.val) * V2 := by
        rw [show V2 * V2ᴴ = symProjector ⊗ₖ symProjector by simp only [V2, conjTranspose_kronecker,
            ← mul_kronecker_mul, spinTwoIsometry_mul_conjTranspose],
          kronecker_mul_symProjectorEight, kron8, ← symProjectorEight_mul_legKronecker,
          symProjectorEight_mul_kronecker]
    _ = _ := by simp only [V2, Matrix.mul_assoc]

/-! ### Exact frustration-free two-site parent Hamiltonian on the torus -/
private theorem zmod_ne_add_one {n : ℕ} [Fact (1 < n)] (x : ZMod n) : x ≠ x + 1 := fun h => by
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by have := Fact.out (p := 1 < n); omega)
  exact one_ne_zero (add_left_cancel (a := x) (by simpa using h.symm))
private theorem torus_right_ne {w h : ℕ} [Fact (1 < w)] (u : TorusVertex w h) :
    u ≠ (u.1 + 1, u.2) := fun e => zmod_ne_add_one u.1 (congrArg Prod.fst e)
private theorem torus_up_ne {w h : ℕ} [Fact (1 < h)] (u : TorusVertex w h) :
    u ≠ (u.1, u.2 + 1) := fun e => zmod_ne_add_one u.2 (congrArg Prod.snd e)
section TorusHamiltonian
variable {width height : ℕ} [NeZero width] [NeZero height]
local notation "TV" => TorusVertex width height
/-- Two-site spin-4 bond projector \(P_{S=4}^{(u,v)}\) and torus parent Hamiltonian
\(H_{\mathrm{AKLT}} = \sum_{\langle u, v \rangle} P_{S=4}^{(u, v)}\). -/
noncomputable def akltBondProjector (u v : TV) : Matrix (TV → Fin 5) (TV → Fin 5) ℂ :=
  Matrix.of fun σ τ => if ∀ w, w ≠ u → w ≠ v → σ w = τ w then spinFourProjector (σ u, σ v)
    (τ u, τ v) else 0
/-- The AKLT bond projector is the highest-spin projector of two spins 2. -/
theorem akltBondProjector_eq_bondProjector (u v : TV) :
    akltBondProjector u v = bondProjector (fun _ : TV ↦ 4) u v := by
  ext σ τ
  simp only [akltBondProjector, bondProjector, of_apply, spinFourProjector_eq_topSpinProjector]
theorem akltBondProjector_mulVec {u v : TV} (huv : u ≠ v) (ψ : (TV → Fin 5) → ℂ)
    (σ : TV → Fin 5) : (akltBondProjector u v *ᵥ ψ) σ = ∑ a : Fin 5, ∑ b : Fin 5,
      spinFourProjector (σ u, σ v) (a, b) * ψ (Function.update (Function.update σ u a) v b) := by
  simp only [mulVec, dotProduct, akltBondProjector, of_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Fintype.sum_prod_type']
  refine Finset.sum_bij (fun τ _ => (τ u, τ v)) (fun _ _ => Finset.mem_univ _)
    (fun τ₁ h₁ τ₂ h₂ hEq => funext fun w => if hwu : w = u then hwu ▸ (Prod.mk.inj hEq).1 else
      if hwv : w = v then hwv ▸ (Prod.mk.inj hEq).2 else
        ((Finset.mem_filter.mp h₁).2 w hwu hwv).symm.trans ((Finset.mem_filter.mp h₂).2 w hwu hwv))
    (fun ⟨a, b⟩ _ => ⟨Function.update (Function.update σ u a) v b, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun w hwu hwv => by simp [hwv, hwu]⟩, by simp [huv]⟩)
    (fun τ hτ => by congr 2; funext w; exact if hwv : w = v then by simp [hwv] else
      if hwu : w = u then by simp [hwu, huv] else by simp [hwv, hwu,
        (Finset.mem_filter.mp hτ).2 w hwu hwv])
theorem akltBondProjector_conjTranspose (u v : TV) :
    (akltBondProjector u v)ᴴ = akltBondProjector u v := by
  ext σ τ; simp only [conjTranspose_apply, akltBondProjector, of_apply]; split_ifs with h1 h2 h3
  · exact congrFun (congrFun spinFourProjector_conjTranspose (σ u, σ v)) (τ u, τ v)
  · exact absurd (fun w hwu hwv => (h1 w hwu hwv).symm) h2
  · exact absurd (fun w hwu hwv => (h3 w hwu hwv).symm) h1
  · exact star_zero _
theorem akltBondProjector_mul_self {u v : TV} (huv : u ≠ v) :
    akltBondProjector u v * akltBondProjector u v = akltBondProjector u v := by
  ext σ τ; change (akltBondProjector u v *ᵥ (fun ρ => akltBondProjector u v ρ τ)) σ = _
  rw [akltBondProjector_mulVec huv]; simp only [akltBondProjector, of_apply]
  by_cases hr : ∀ w, w ≠ u → w ≠ v → σ w = τ w
  · rw [ite_eq_left hr, ← congrFun (congrFun spinFourProjector_mul_self (σ u, σ v)) (τ u, τ v),
      Matrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [ite_eq_left (fun w hwu hwv => by simp [hwv, hwu, hr w hwu hwv]),
        Function.update_of_ne huv, Function.update_self, Function.update_self]
  · rw [ite_eq_right hr]; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      rw [ite_eq_right (fun H => hr fun w hwu hwv => by simpa [hwv, hwu] using H w hwu hwv),
        mul_zero]
theorem akltBondProjector_posSemidef {u v : TV} (huv : u ≠ v) :
    (akltBondProjector u v).PosSemidef := by
  rw [← akltBondProjector_mul_self huv]; nth_rw 1 [← akltBondProjector_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _
noncomputable def akltParentHamiltonian (width height : ℕ) [NeZero width] [NeZero height] :
    Matrix (TorusVertex width height → Fin 5) (TorusVertex width height → Fin 5) ℂ :=
  ∑ u, (akltBondProjector u (u.1 + 1, u.2) + akltBondProjector u (u.1, u.2 + 1))
theorem akltParentHamiltonian_conjTranspose : (akltParentHamiltonian width height)ᴴ =
    akltParentHamiltonian width height := by simp only [akltParentHamiltonian, conjTranspose_sum,
      conjTranspose_add, akltBondProjector_conjTranspose]
theorem akltParentHamiltonian_posSemidef [Fact (1 < width)] [Fact (1 < height)] :
    (akltParentHamiltonian width height).PosSemidef := Finset.sum_induction _ Matrix.PosSemidef
  (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun u _ =>
    (akltBondProjector_posSemidef (torus_right_ne u)).add
      (akltBondProjector_posSemidef (torus_up_ne u))
/-- Frustration-free characterization of the zero-energy ground space of `akltParentHamiltonian`. -/
theorem akltParentHamiltonian_mulVec_eq_zero_iff [Fact (1 < width)] [Fact (1 < height)]
    (ψ : (TV → Fin 5) → ℂ) : akltParentHamiltonian width height *ᵥ ψ = 0 ↔ ∀ u : TV,
      akltBondProjector u (u.1 + 1, u.2) *ᵥ ψ = 0 ∧ akltBondProjector u (u.1, u.2 + 1) *ᵥ ψ = 0 :=
  ⟨fun hzero => by
    let ns (f : (TV → Fin 5) → ℂ) : ℝ := ∑ σ, Complex.normSq (f σ)
    have hproj {u v : TV} (huv : u ≠ v) : (star ψ ⬝ᵥ (akltBondProjector u v *ᵥ ψ)).re =
        ns (akltBondProjector u v *ᵥ ψ) := by
      dsimp only [ns]; rw [← dotProduct_star_self_re, star_mulVec, ← dotProduct_mulVec,
        mulVec_mulVec, akltBondProjector_conjTranspose, akltBondProjector_mul_self huv]
    have hre := congrArg Complex.re (by rw [hzero, dotProduct_zero] :
      star ψ ⬝ᵥ (akltParentHamiltonian width height *ᵥ ψ) = 0)
    simp only [akltParentHamiltonian, sum_mulVec, dotProduct_sum, add_mulVec, dotProduct_add,
      Complex.re_sum, Complex.add_re, Complex.zero_re] at hre
    simp_rw [hproj (torus_right_ne _), hproj (torus_up_ne _)] at hre
    have hnn (f) : 0 ≤ ns f := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have h0 (f) (hf : ns f = 0) : f = 0 := funext fun σ => Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hf σ (by simp))
    exact fun u => ((add_eq_zero_iff_of_nonneg (hnn _) (hnn _)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => add_nonneg (hnn _) (hnn _)).mp hre u
        (Finset.mem_univ u))).imp (h0 _) (h0 _),
  fun hall => by
    rw [akltParentHamiltonian, sum_mulVec]
    exact Finset.sum_eq_zero fun u _ => by rw [add_mulVec, (hall u).1, (hall u).2, add_zero]⟩
section
variable [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (2 < height)]
/-- Projected-singlet formula for `akltSpin2PEPS` on tori with periods at least three. -/
theorem stateCoeff_akltSpin2PEPS (σ : TV → Fin 5) : stateCoeff (akltSpin2PEPS width height) σ =
    ∑ τ : TV → Leg4, (∏ v, spinTwoIsometryᴴ (σ v) (τ v)) *
      ∏ v, (singletY (τ (v.1 + 1, v.2) 3) (τ v 1) * singletY (τ (v.1, v.2 + 1) 2) (τ v 0)) := by
  rw [← sitewiseSpinTwoIsometry_conjTranspose_mulVec_akltPEPS, mulVec, dotProduct]
  simp_rw [sitewise_conjTranspose_apply, stateCoeff_akltPEPS, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => by
    simp_rw [← mul_assoc, ← Finset.sum_mul]; congr 1
    refine (sum_prod_mul_prod (fun v s => spinTwoIsometryᴴ (σ v) (finFunctionFinEquiv.symm s))
      (fun v s => symProjector (finFunctionFinEquiv.symm s) (τ v))).trans
      (Finset.prod_congr rfl fun v _ => ?_)
    rw [← congrFun (congrFun spinTwoIsometry_conjTranspose_mul_symProjector (σ v)) (τ v),
      Matrix.mul_apply]
    exact Fintype.sum_equiv finFunctionFinEquiv.symm _
      (fun s => spinTwoIsometryᴴ (σ v) s * symProjector s (τ v)) fun _ => rfl
open MvPolynomial

/-- Splitting the leg labels into the two labels of every bond. -/
private def legsEquivBonds : (TV → Fin 4 → Fin 2) ≃ (TV → (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) where
  toFun τ v := ((τ v 1, τ (v.1 + 1, v.2) 3), (τ v 0, τ (v.1, v.2 + 1) 2))
  invFun q v := ![(q v).2.1, (q v).1.1, (q (v.1, v.2 - 1)).2.2, (q (v.1 - 1, v.2)).1.2]
  left_inv τ := by
    funext v k
    fin_cases k <;> simp
  right_inv q := by
    funext v
    simp

/-- The polynomial of the spin-2 AKLT PEPS is the product over all bonds of the difference of the
two variables of the bond. -/
theorem polynomial_akltSpin2PEPS :
    polynomial (fun _ : TV ↦ 4) (stateCoeff (akltSpin2PEPS width height)) =
      ∏ v : TV, ((X (v.1 + 1, v.2) - X v) * (X (v.1, v.2 + 1) - X v)) := by
  have hσ (τ : TV → Fin 4 → Fin 2) : ∑ σ : TV → Fin 5, (∏ v, spinTwoIsometryᴴ (σ v) (τ v)) •
      monomial (Finsupp.equivFunOnFinite.symm fun v ↦ (σ v).val)
        (∏ v, (√(Nat.choose 4 (σ v) : ℝ) : ℂ)) =
      ∏ v, (X v : MvPolynomial TV ℂ) ^ legWeight (τ v) := by
    have hm (v : TV) : ∑ m : Fin 5, C (spinTwoIsometryᴴ m (τ v) * √(Nat.choose 4 m : ℝ)) *
        (X v : MvPolynomial TV ℂ) ^ m.val = X v ^ legWeight (τ v) := by
      have hlt : legWeight (τ v) < 5 := Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))
      rw [Finset.sum_eq_single ⟨legWeight (τ v), hlt⟩ (fun m _ hm ↦ by
        rw [isometryConj_apply, ite_eq_right fun h ↦ hm (Fin.ext h.symm), zero_mul, C_0, zero_mul])
        (by simp), isometryConj_apply, ite_eq_left rfl, inv_mul_cancel₀ (sqrt_choose_ne_zero _),
        C_1, one_mul]
    simp_rw [← hm, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), smul_eq_C_mul, ← mul_assoc, ← C_mul,
      ← Finset.prod_mul_distrib, map_prod, ← Finset.prod_mul_distrib]
    rfl
  have hleg (s : Fin 4 → Fin 2) : legWeight s = s 0 + s 1 + s 2 + s 3 := by
    revert s; decide +kernel
  have hbond (x y : MvPolynomial TV ℂ) :
      ∑ p : Fin 2 × Fin 2, C (singletY p.2 p.1) * (x ^ p.1.val * y ^ p.2.val) = y - x := by
    simp [Fintype.sum_prod_type, singletY]
    ring
  have hτ (τ : TV → Fin 4 → Fin 2) : ∏ v, (X v : MvPolynomial TV ℂ) ^ legWeight (τ v) =
      ∏ v, ((X v ^ (τ v 1).val * X (v.1 + 1, v.2) ^ (τ (v.1 + 1, v.2) 3).val) *
        (X v ^ (τ v 0).val * X (v.1, v.2 + 1) ^ (τ (v.1, v.2 + 1) 2).val)) := by
    simp only [hleg, pow_add, Finset.prod_mul_distrib]
    rw [← prod_torus_sub_fst fun a _ ↦ (X a : MvPolynomial TV ℂ) ^ (τ a 3).val,
      ← prod_torus_sub_snd fun a _ ↦ (X a : MvPolynomial TV ℂ) ^ (τ a 2).val]
    ring
  calc _ = ∑ τ : TV → Fin 4 → Fin 2, C (∏ v, (singletY (τ (v.1 + 1, v.2) 3) (τ v 1) *
        singletY (τ (v.1, v.2 + 1) 2) (τ v 0))) * ∏ v, X v ^ legWeight (τ v) := by
        simp_rw [polynomial, Fintype.linearCombination_apply, stateCoeff_akltSpin2PEPS,
          Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        simp_rw [← hσ, Finset.mul_sum, mul_comm (∏ v, spinTwoIsometryᴴ _ _), mul_smul,
          smul_eq_C_mul]
    _ = ∑ q : TV → (Fin 2 × Fin 2) × (Fin 2 × Fin 2), ∏ v,
        ((C (singletY (q v).1.2 (q v).1.1) *
          (X v ^ (q v).1.1.val * X (v.1 + 1, v.2) ^ (q v).1.2.val)) *
        (C (singletY (q v).2.2 (q v).2.1) *
          (X v ^ (q v).2.1.val * X (v.1, v.2 + 1) ^ (q v).2.2.val))) := by
        refine Fintype.sum_equiv legsEquivBonds _ _ fun τ ↦ ?_
        rw [hτ, map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        simp only [legsEquivBonds, Equiv.coe_fn_mk, C_mul]
        ring
    _ = _ := by
        rw [← Fintype.prod_sum fun (v : TV) (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ↦
          (C (singletY p.1.2 p.1.1) * (X v ^ p.1.1.val * X (v.1 + 1, v.2) ^ p.1.2.val)) *
          (C (singletY p.2.2 p.2.1) *
            ((X v : MvPolynomial TV ℂ) ^ p.2.1.val * X (v.1, v.2 + 1) ^ p.2.2.val))]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [Fintype.sum_prod_type, ← hbond, ← hbond, Finset.sum_mul_sum]

private theorem dvd_polynomial_akltSpin2PEPS {u : TV} {p : MvPolynomial TV ℂ}
    (h : p ∣ (X (u.1 + 1, u.2) - X u) * (X (u.1, u.2 + 1) - X u)) :
    p ∣ polynomial (fun _ : TV ↦ 4) (stateCoeff (akltSpin2PEPS width height)) :=
  h.trans <| by
    rw [polynomial_akltSpin2PEPS]
    exact Finset.dvd_prod_of_mem (fun v : TV ↦ (X (v.1 + 1, v.2) - X v) * (X (v.1, v.2 + 1) - X v))
      (Finset.mem_univ u)

/-- Frustration-freeness on every horizontal nearest-neighbour torus bond. -/
theorem akltBondProjector_horizontal_mulVec_akltSpin2PEPS (u : TV) :
    akltBondProjector u (u.1 + 1, u.2) *ᵥ stateCoeff (akltSpin2PEPS width height) = 0 := by
  rw [akltBondProjector_eq_bondProjector,
    bondProjector_mulVec_eq_zero_iff _ (torusGraph_adj_right u.1 u.2).ne]
  exact dvd_polynomial_akltSpin2PEPS ((dvd_sub_comm.mp dvd_rfl).mul_right _)

/-- Frustration-freeness on every vertical nearest-neighbour torus bond. -/
theorem akltBondProjector_vertical_mulVec_akltSpin2PEPS (u : TV) :
    akltBondProjector u (u.1, u.2 + 1) *ᵥ stateCoeff (akltSpin2PEPS width height) = 0 := by
  rw [akltBondProjector_eq_bondProjector,
    bondProjector_mulVec_eq_zero_iff _ (torusGraph_adj_up u.1 u.2).ne]
  exact dvd_polynomial_akltSpin2PEPS ((dvd_sub_comm.mp dvd_rfl).mul_left _)

/-- Exact zero-energy annihilation of `akltSpin2PEPS` by `akltParentHamiltonian`. -/
theorem akltParentHamiltonian_mulVec_akltSpin2PEPS :
    akltParentHamiltonian width height *ᵥ stateCoeff (akltSpin2PEPS width height) = 0 := by
  rw [akltParentHamiltonian, sum_mulVec]; exact Finset.sum_eq_zero fun u _ => by
    rw [add_mulVec, akltBondProjector_horizontal_mulVec_akltSpin2PEPS,
      akltBondProjector_vertical_mulVec_akltSpin2PEPS, add_zero]

/-- The spin-2 AKLT PEPS is nonzero. -/
theorem stateCoeff_akltSpin2PEPS_ne_zero : stateCoeff (akltSpin2PEPS width height) ≠ 0 := by
  intro h
  have h0 := polynomial_akltSpin2PEPS (width := width) (height := height)
  rw [h, map_zero] at h0
  refine Finset.prod_ne_zero_iff.mpr (fun v _ ↦ mul_ne_zero ?_ ?_) h0.symm
  · exact sub_ne_zero.mpr fun h ↦ (torusGraph_adj_right v.1 v.2).ne (X_injective h).symm
  · exact sub_ne_zero.mpr fun h ↦ (torusGraph_adj_up v.1 v.2).ne (X_injective h).symm

omit [Fact (2 < width)] [Fact (2 < height)] in
/-- The zero-energy space of the torus Hamiltonian is the valence-bond ground space of the torus
graph with a spin 2 at every site. -/
theorem ker_akltParentHamiltonian_eq_groundSpace :
    LinearMap.ker (akltParentHamiltonian width height).mulVecLin =
      groundSpace (fun _ ↦ 4) (torusGraph width height) := by
  ext ψ
  rw [LinearMap.mem_ker, mulVecLin_apply, akltParentHamiltonian_mulVec_eq_zero_iff]
  simp only [groundSpace, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply,
    akltBondProjector_eq_bondProjector]
  refine ⟨fun h u v huv ↦ ?_, fun h u ↦
    ⟨h _ _ (torusGraph_adj_right u.1 u.2), h _ _ (torusGraph_adj_up u.1 u.2)⟩⟩
  have hsymm (h' : bondProjector (fun _ : TV ↦ 4) v u *ᵥ ψ = 0) :
      bondProjector (fun _ : TV ↦ 4) u v *ᵥ ψ = 0 := by
    rw [bondProjector_mulVec_eq_zero_iff _ huv.ne]
    rw [bondProjector_mulVec_eq_zero_iff _ huv.ne'] at h'
    rwa [← neg_sub, neg_dvd]
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  rcases huv with ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂ | h₂⟩ <;> dsimp only at h₁ h₂ <;> subst h₁ h₂
  exacts [(h _).1, hsymm (h _).1, (h _).2, hsymm (h _).2]

/-- **Uniqueness of the AKLT ground state.** On a torus with periods at least three, the zero-energy
space of the AKLT Hamiltonian is spanned by the spin-2 AKLT PEPS. Source: arXiv:2011.12127,
`Papers/2011.12127/TN-Review-main.tex`, line 1458, which states without proof that the 2D AKLT model
on the square lattice has a unique ground state. -/
theorem ker_akltParentHamiltonian : LinearMap.ker (akltParentHamiltonian width height).mulVecLin =
    ℂ ∙ stateCoeff (akltSpin2PEPS width height) := by
  have hdeg (v : TV) : (torusGraph width height).degree v = 4 := by
    rw [← card_incidentEdge, ← Fintype.card_congr (torusIncidentLegEquiv v), Fintype.card_fin]
  have h1 := finrank_groundSpace_eq_one (fun _ ↦ 4) (torusGraph width height) fun v ↦ (hdeg v).symm
  rw [ker_akltParentHamiltonian_eq_groundSpace]
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem, ← ker_akltParentHamiltonian_eq_groundSpace]
    exact akltParentHamiltonian_mulVec_akltSpin2PEPS
  · rw [h1, finrank_span_singleton stateCoeff_akltSpin2PEPS_ne_zero]
end
end TorusHamiltonian
end TNLean.PEPS
