/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Boundary.BoundaryClosedness
import TNLean.MPS.Operator.Boundary.WeakHopfRepresentation
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix

/-!
# Nonunital weak-Hopf representations and isometric physical lifting

By `MixedWeakHopfRealizationObstruction`, extending an active-space operator tensor by zero
onto unused physical summands via an isometry `J : Matrix (Fin d_enl) (Fin d_act) ℂ`
(`Jᴴ * J = 1`) obstructs any **unital** weak-Hopf representation (`φ(1) = 1`) whenever
`J * Jᴴ ≠ 1`, because faithfulness of the dual representation forces every diagonal letter
to be nonzero.

This module relaxes physical unitality from `φ(1) = 1` to a **nonunital** complex
`∗`-homomorphism `φ : H →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ` (`φ(xy) = φ(x)φ(y)`,
`φ(x^*) = φ(x)ᴴ`), keeping all remaining weak-Hopf representation axioms intact:

1. `NonunitalWeakHopfRepresentation`: records the nonunital physical `∗`-representation `φ`,
   faithful convolution-dual bond representation `ψ`, multiplicative star-preserving
   comultiplication `Δ`, and normalized canonical integral `(Ω, T)`. Every unital
   `WeakHopfRepresentation` embeds canonically via `WeakHopfRepresentation.toNonunital`.
2. **Represented coproduct and matrix averaging:** at every positive length `N > 0`,
   `rep N` is multiplicative and star-preserving, `rep N 1` is an orthogonal projection
   (`(rep N 1)^2 = rep N 1`, `(rep N 1)ᴴ = rep N 1`), boundaries realize `rep N` with
   length-independent adjoint boundaries, and the matrix averaging map `averageMatrix n`
   satisfies `averageMatrix n 1 = rep n 1` and
   `completedParentMatrix n (1 - P) = 1 - averageMatrix n P`.
3. **General isometric physical lifting (`WeakHopfRepresentation.isometricLift`):** any
   unital `WeakHopfRepresentation` on `Fin d_act` lifts along any isometry
   `J : Matrix (Fin d_enl) (Fin d_act) ℂ` (`Jᴴ * J = 1`) to a
   `NonunitalWeakHopfRepresentation` on `Fin d_enl` with:
   * `phys 1 = J * Jᴴ` (exact projection onto the active physical subspace),
   * `tensor = changePhysicalBasis J W.tensor` verbatim,
   * `rep n x = singleKrausMap (piKronecker fun _ ↦ J) (W.rep n x)` at every length `n`,
   * `averageMatrix n (singleKrausMap J_n P_act) =`
     `singleKrausMap J_n (W.toNonunital.averageMatrix n P_act)`,
   * exact recovery of the ambient canonical parent `1 - E_nonunital(P_enl) = 1 - P_enl`
     whenever `P_enl = J_n * P_act * J_nᴴ` and the active average fixes `P_act`.

## References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5, lines 1236--1320 and
  1584--1692; Appendix B, lines 2463--2466.
* Molnár et al., arXiv:2204.05940v1, Section 4, Proposition 5.4, and Section 6.
* `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`.
-/

open scoped Matrix TensorProduct BigOperators
open WithConv
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

noncomputable section

namespace MPOTensor

variable {H : Type*} [Ring H] [Algebra ℂ H] [Coalgebra ℂ H]
variable {d d_act d_enl D : ℕ}

/-! ### Multiplicativity of `weakHopfRep` without physical unitality -/

omit [Coalgebra ℂ H] in
private theorem mul'_map_mul_eq_sum_nonunital {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : ι → ι → H →ₗ[ℂ] ℂ) (G : κ → κ → H →ₗ[ℂ] ℂ)
    (hF : ∀ s t x y, F s t (x * y) = ∑ u, F s u x * F u t y)
    (hG : ∀ s t x y, G s t (x * y) = ∑ u, G s u x * G u t y)
    (s t : ι) (σ τ : κ) (p q : H ⊗[ℂ] H) :
    LinearMap.mul' ℂ ℂ (TensorProduct.map (F s t) (G σ τ) (p * q)) =
      ∑ u, ∑ υ, LinearMap.mul' ℂ ℂ (TensorProduct.map (F s u) (G σ υ) p) *
        LinearMap.mul' ℂ ℂ (TensorProduct.map (F u t) (G υ τ) q) := by
  induction p using TensorProduct.inductionOn with
  | add p p' hp hp' => simp only [add_mul, map_add, hp, hp', Finset.sum_add_distrib]
  | tmul a b =>
    induction q using TensorProduct.inductionOn with
    | add q q' hq hq' => simp only [mul_add, map_add, hq, hq', Finset.sum_add_distrib]
    | tmul a' b' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, hF, hG, Finset.sum_mul_sum]
      refine Finset.sum_congr₂ fun u _ υ _ ↦ ?_
      ring

/-- The represented iterated coproduct `weakHopfRep φ N` is multiplicative at every positive
length `N > 0` whenever `Δ` and `φ` are multiplicative — physical unitality is not required. -/
theorem weakHopfRep_mul_of_mul
    (hmul : ∀ x y : H, Coalgebra.comul (R := ℂ) (x * y) =
      Coalgebra.comul x * Coalgebra.comul y)
    (φ : H →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hφ_mul : ∀ x y : H, φ (x * y) = φ x * φ y)
    {N : ℕ} (hN : 0 < N) (x y : H) :
    weakHopfRep φ N (x * y) = weakHopfRep φ N x * weakHopfRep φ N y := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  clear hN
  have hφ : ∀ (s t : Fin d) (x y : H),
      (dualCoefficient φ s t).ofConv (x * y) =
        ∑ u, (dualCoefficient φ s u).ofConv x * (dualCoefficient φ u t).ofConv y := by
    intro s t x y
    change φ (x * y) s t = ∑ u, φ x s u * φ y u t
    rw [hφ_mul, Matrix.mul_apply]
  induction N generalizing x y with
  | zero =>
    ext σ τ
    rw [Matrix.mul_apply, weakHopfRep_one_apply, hφ_mul, Matrix.mul_apply,
      ← (Equiv.funUnique (Fin 1) (Fin d)).symm.sum_comp]
    simp [weakHopfRep_one_apply]
  | succ N ih =>
    have hG : ∀ (σ τ : Fin (N + 1) → Fin d) (x y : H),
        (weakHopfCoeff φ σ τ).ofConv (x * y) =
          ∑ υ, (weakHopfCoeff φ σ υ).ofConv x * (weakHopfCoeff φ υ τ).ofConv y := by
      intro σ τ x y
      have := congrArg (fun M ↦ M σ τ) (ih x y)
      simpa only [weakHopfRep_apply, Matrix.mul_apply] using this
    ext σ τ
    rw [weakHopfRep_succ_apply, hmul, mul'_map_mul_eq_sum_nonunital _ _ hφ hG, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ ↦ Fin d).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, weakHopfRep_succ_apply, Fin.cons_zero, Fin.tail_def,
      Fin.cons_succ]

/-! ### Nonunital weak-Hopf representation structure -/

/-- A possibly **nonunital** complex weak-Hopf MPO representation with a canonical integral.

This relaxes `WeakHopfRepresentation` solely by allowing the physical `∗`-representation
`phys : H →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ` to be nonunital (`phys 1` is an orthogonal
projection rather than necessarily `1`), retaining multiplicativity, star preservation,
faithfulness of the convolution-dual representation `virt`, multiplicativity and star
compatibility of `Δ`, and the GLM23 Appendix B integral normalization
`∑ Δ(Ω_{(1)}) Δ(T(Ω_{(2)})) = Δ(1)`.

In particular, any unital `WeakHopfRepresentation` on an active physical space lifts along
any isometry `J : Matrix (Fin d_enl) (Fin d_act) ℂ` (`Jᴴ * J = 1`) to a
`NonunitalWeakHopfRepresentation` on the enlarged physical space with `phys 1 = J * Jᴴ`,
bypassing the unital zero-padding obstruction of `MixedWeakHopfRealizationObstruction`.
Source: arXiv:2203.12563v3, Section 5 and Appendix B;
`docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`. -/
structure NonunitalWeakHopfRepresentation (H : Type*) [Ring H] [Algebra ℂ H] [Coalgebra ℂ H]
    [StarRing H] [StarModule ℂ H] (d D : ℕ) where
  /-- The (possibly nonunital) physical linear representation `φ`. -/
  phys : H →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ
  /-- Multiplicativity of the physical representation: `φ(xy) = φ(x) φ(y)`. -/
  phys_mul : ∀ x y : H, phys (x * y) = phys x * phys y
  /-- Star compatibility of the physical representation: `φ(x^*) = φ(x)ᴴ`. -/
  phys_star : ∀ x : H, phys (star x) = (phys x)ᴴ
  /-- The faithful representation of the convolution dual on the bond space. -/
  virt : WithConv (H →ₗ[ℂ] ℂ) →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ
  /-- Faithfulness of the bond representation. -/
  virt_injective : Function.Injective virt
  /-- The comultiplication is multiplicative. -/
  comul_mul : ∀ x y : H, Coalgebra.comul (R := ℂ) (x * y) =
    Coalgebra.comul x * Coalgebra.comul y
  /-- The comultiplication preserves the involution. -/
  comul_star : ∀ x : H, Coalgebra.comul (R := ℂ) (star x) = star (Coalgebra.comul x)
  /-- The linear map `T` used with the canonical integral. -/
  pullThrough : H →ₗ[ℂ] H
  /-- The canonical integral `Ω`. -/
  integral : H
  /-- GLM23 Appendix B: `∑ Δ(Ω_{(1)}) Δ(T(Ω_{(2)})) = Δ(1)`. -/
  mul'_map_comul_integral :
    LinearMap.mul' ℂ (H ⊗[ℂ] H) (TensorProduct.map Coalgebra.comul
      (Coalgebra.comul ∘ₗ pullThrough) (Coalgebra.comul integral)) = Coalgebra.comul 1

namespace NonunitalWeakHopfRepresentation

variable [StarRing H] [StarModule ℂ H] (W : NonunitalWeakHopfRepresentation H d D)

/-- The operator tensor of the nonunital representation. -/
def tensor : MPOTensor d D := ofDualRepresentation W.phys W.virt

/-- The represented iterated coproduct on `N` sites. -/
def rep (N : ℕ) : H →ₗ[ℂ] Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  weakHopfRep W.phys N

/-- A chosen boundary realizing each element at every length. -/
def boundary (x : H) : Matrix (Fin D) (Fin D) ℂ :=
  (exists_mpoWithBoundary_eq_weakHopfRep W.phys W.virt W.virt_injective x).choose

/-- The chosen boundary of `x` realizes `ρ_N(x)` at every length. -/
@[simp] theorem mpoWithBoundary_boundary (x : H) (N : ℕ) :
    mpoWithBoundary W.tensor (W.boundary x) N = W.rep N x :=
  (exists_mpoWithBoundary_eq_weakHopfRep W.phys W.virt W.virt_injective x).choose_spec N

/-- The represented coproduct is multiplicative at every positive length. -/
theorem rep_mul {N : ℕ} (hN : 0 < N) (x y : H) :
    W.rep N (x * y) = W.rep N x * W.rep N y :=
  weakHopfRep_mul_of_mul W.comul_mul W.phys W.phys_mul hN x y

/-- The represented coproduct preserves the involution at every length. -/
theorem rep_star (N : ℕ) (x : H) : W.rep N (star x) = (W.rep N x)ᴴ := by
  ext σ τ
  change (weakHopfCoeff W.phys σ τ).ofConv (star x) =
    star ((weakHopfCoeff W.phys τ σ).ofConv x)
  rw [weakHopfCoeff, weakHopfCoeff,
    ← star_dualCoefficient_prod W.comul_star W.phys W.phys_star σ τ]
  exact (star_star _).symm

/-- The represented unit `Q_N = ρ_N(1)` is idempotent at every positive length. -/
theorem rep_one_mul_self {N : ℕ} (hN : 0 < N) :
    W.rep N 1 * W.rep N 1 = W.rep N 1 := by
  rw [← W.rep_mul hN, one_mul]

/-- The represented unit `Q_N = ρ_N(1)` is Hermitian at every length. -/
theorem rep_one_isHermitian (N : ℕ) : (W.rep N 1).IsHermitian := by
  change (W.rep N 1)ᴴ = W.rep N 1
  rw [← W.rep_star N 1, star_one]

/-- The arbitrary-boundary range is closed under conjugate transposition, with one adjoint
boundary working at all lengths. -/
theorem exists_conjTranspose_mpoWithBoundary_eq (X : Matrix (Fin D) (Fin D) ℂ) :
    ∃ Y : Matrix (Fin D) (Fin D) ℂ, ∀ N : ℕ,
      (mpoWithBoundary W.tensor X N)ᴴ = mpoWithBoundary W.tensor Y N :=
  exists_adjointBoundary_of_dualRepresentation W.comul_star W.phys W.phys_star
    W.virt W.virt_injective X

private theorem comul_mul'_map (p : H ⊗[ℂ] H) :
    Coalgebra.comul (R := ℂ) (LinearMap.mul' ℂ H (TensorProduct.map LinearMap.id
      W.pullThrough p)) =
      LinearMap.mul' ℂ (H ⊗[ℂ] H) (TensorProduct.map Coalgebra.comul
        (Coalgebra.comul ∘ₗ W.pullThrough) p) := by
  induction p using TensorProduct.inductionOn with
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul a b => simp [W.comul_mul]

/-- The integral identity in `H`: `∑ Ω_{(1)} T(Ω_{(2)}) = 1`. -/
theorem mul'_map_integral :
    LinearMap.mul' ℂ H (TensorProduct.map LinearMap.id W.pullThrough
      (Coalgebra.comul W.integral)) = 1 := by
  apply Coalgebra.comul_injective (R := ℂ)
  rw [W.comul_mul'_map, W.mul'_map_comul_integral]

/-- Normalized integral identity on `N > 0` sites:
`∑ ρ_N(Ω_{(1)}) ρ_N(T(Ω_{(2)})) = ρ_N(1)`. -/
theorem sum_rep_mul_rep_pullThrough {ι : Type*} (𝓡 : Coalgebra.Repr ℂ W.integral ι)
    {N : ℕ} (hN : 0 < N) :
    ∑ i ∈ 𝓡.index, W.rep N (𝓡.left i) * W.rep N (W.pullThrough (𝓡.right i)) =
      W.rep N 1 := by
  rw [← W.mul'_map_integral, ← 𝓡.eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply,
    W.rep_mul hN]

/-- The nonunital weak-Hopf averaging map on `n`-site operators,
`E_n(P) = ∑ ρ_n(Ω_{(1)}) P ρ_n(T(Ω_{(2)}))`, defined intrinsically from `Δ(Ω)`. -/
def averageMatrix (n : ℕ) (P : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ
      (fun x y ↦ W.rep n x * P * W.rep n (W.pullThrough y))
      (fun x x' y ↦ by simp only [map_add, Matrix.add_mul])
      (fun c x y ↦ by simp only [map_smul, Matrix.smul_mul])
      (fun x y y' ↦ by simp only [map_add, Matrix.mul_add])
      (fun c x y ↦ by simp only [map_smul, Matrix.mul_smul]))
    (Coalgebra.comul W.integral)

/-- Any Sweedler representation of `Δ(Ω)` computes `W.averageMatrix`. -/
theorem averageMatrix_eq_sum {n : ℕ} {ι : Type*} (𝓡 : Coalgebra.Repr ℂ W.integral ι)
    (P : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    W.averageMatrix n P = ∑ i ∈ 𝓡.index,
      W.rep n (𝓡.left i) * P * W.rep n (W.pullThrough (𝓡.right i)) := by
  rw [averageMatrix, ← 𝓡.eq, map_sum]
  rfl

/-- The nonunital average of the identity is `Q_n = ρ_n(1)`. -/
theorem averageMatrix_one {n : ℕ} (hn : 0 < n) :
    W.averageMatrix n 1 = W.rep n 1 := by
  let 𝓡 := Coalgebra.Repr.arbitrary ℂ W.integral
  rw [W.averageMatrix_eq_sum 𝓡, ← W.sum_rep_mul_rep_pullThrough 𝓡 hn]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_one]

/-- The nonunital average is linear (preserves subtraction). -/
theorem averageMatrix_sub (n : ℕ) (P P' : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    W.averageMatrix n (P - P') = W.averageMatrix n P - W.averageMatrix n P' := by
  let 𝓡 := Coalgebra.Repr.arbitrary ℂ W.integral
  simp only [W.averageMatrix_eq_sum 𝓡, ← Finset.sum_sub_distrib, Matrix.mul_sub, Matrix.sub_mul]

/-- The nonunital average is continuous in the local operator. -/
theorem continuous_averageMatrix (n : ℕ) : Continuous (W.averageMatrix n) := by
  change Continuous fun P ↦ W.averageMatrix n P
  simp_rw [W.averageMatrix_eq_sum (Coalgebra.Repr.arbitrary ℂ W.integral)]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

/-- The ambient-completed parent interaction obtained from a nonunital average of a parent
operator `h`: `E_n(h) + (1 - Q_n)`. -/
def completedParentMatrix (n : ℕ) (h : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  W.averageMatrix n h + (1 - W.rep n 1)

/-- For `h = 1 - P`, the ambient-completed average `E_n(1 - P) + (1 - Q_n)` coincides
identically with the ambient complement `1 - E_n(P)` of the averaged support projection. -/
theorem completedParentMatrix_one_sub {n : ℕ} (hn : 0 < n)
    (P : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    W.completedParentMatrix n (1 - P) = 1 - W.averageMatrix n P := by
  rw [completedParentMatrix, W.averageMatrix_sub, W.averageMatrix_one hn]
  abel

end NonunitalWeakHopfRepresentation

/-! ### Canonical embedding and general isometric physical lifting -/

namespace WeakHopfRepresentation

variable [StarRing H] [StarModule ℂ H]

/-- Every unital `WeakHopfRepresentation` is canonically a `NonunitalWeakHopfRepresentation`
with identical physical representation, operator tensor, and iterated coproduct. -/
def toNonunital (W : WeakHopfRepresentation H d D) :
    NonunitalWeakHopfRepresentation H d D where
  phys := W.phys.toLinearMap
  phys_mul x y := map_mul W.phys x y
  phys_star := W.phys_star
  virt := W.virt
  virt_injective := W.virt_injective
  comul_mul := W.comul_mul
  comul_star := W.comul_star
  pullThrough := W.pullThrough
  integral := W.integral
  mul'_map_comul_integral := W.mul'_map_comul_integral

@[simp] theorem toNonunital_tensor (W : WeakHopfRepresentation H d D) :
    W.toNonunital.tensor = W.tensor := rfl

@[simp] theorem toNonunital_rep (W : WeakHopfRepresentation H d D) (N : ℕ) :
    W.toNonunital.rep N = W.rep N := rfl

/-- The physical conjugation linear map `x ↦ J * W.phys x * Jᴴ` for a matrix `J`. -/
private def conjPhysLinearMap (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) :
    H →ₗ[ℂ] Matrix (Fin d_enl) (Fin d_enl) ℂ where
  toFun x := J * W.phys x * Jᴴ
  map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- **General isometric physical lifting of a weak-Hopf representation.**
Any unital `WeakHopfRepresentation` on an active physical space `Fin d_act` lifts along
any physical isometry `J : Matrix (Fin d_enl) (Fin d_act) ℂ` (`Jᴴ * J = 1`) to a
`NonunitalWeakHopfRepresentation` on the enlarged physical space `Fin d_enl`, relaxing
unitality to `φ_enl(1) = J * Jᴴ` while preserving multiplicativity, star compatibility,
faithfulness of the bond representation, and the normalized integral identity.
Source: `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`. -/
def isometricLift (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1) :
    NonunitalWeakHopfRepresentation H d_enl D where
  phys := conjPhysLinearMap W J
  phys_mul x y := by
    change J * W.phys (x * y) * Jᴴ = (J * W.phys x * Jᴴ) * (J * W.phys y * Jᴴ)
    rw [map_mul]
    calc J * (W.phys x * W.phys y) * Jᴴ
        = J * W.phys x * (1 * W.phys y) * Jᴴ := by simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = J * W.phys x * ((Jᴴ * J) * W.phys y) * Jᴴ := by rw [hJ]
      _ = (J * W.phys x * Jᴴ) * (J * W.phys y * Jᴴ) := by simp only [Matrix.mul_assoc]
  phys_star x := by
    change J * W.phys (star x) * Jᴴ = (J * W.phys x * Jᴴ)ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      W.phys_star, Matrix.mul_assoc]
  virt := W.virt
  virt_injective := W.virt_injective
  comul_mul := W.comul_mul
  comul_star := W.comul_star
  pullThrough := W.pullThrough
  integral := W.integral
  mul'_map_comul_integral := W.mul'_map_comul_integral

/-- The lifted representation maps `1 ∈ H` to the active-subspace orthogonal projection
`J * Jᴴ`. -/
@[simp] theorem isometricLift_phys_one (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1) :
    (W.isometricLift J hJ).phys 1 = J * Jᴴ := by
  change J * W.phys 1 * Jᴴ = J * Jᴴ
  rw [map_one, Matrix.mul_one]

/-- The operator tensor of `W.isometricLift J hJ` equals `changePhysicalBasis J W.tensor`
verbatim. -/
theorem isometricLift_tensor (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1) :
    (W.isometricLift J hJ).tensor = changePhysicalBasis J W.tensor := by
  funext ⟨i, j⟩
  have hcoeff : dualCoefficient (W.isometricLift J hJ).phys i j =
      ∑ p : Fin d_act, ∑ q : Fin d_act,
        (J i p * star (J j q)) • dualCoefficient W.phys.toLinearMap p q := by
    apply WithConv.ofConv_injective
    ext x
    simp only [WithConv.ofConv_sum, WithConv.ofConv_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    change (J * W.phys x * Jᴴ) i j =
      ∑ p : Fin d_act, ∑ q : Fin d_act, J i p * star (J j q) * W.phys x p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  change W.virt (dualCoefficient (W.isometricLift J hJ).phys i j) =
    changePhysicalBasis J W.tensor (i, j)
  rw [hcoeff, map_sum]
  ext α β
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    changePhysicalBasis, physicalSlice, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  change J i p * star (J j q) * W.tensor (p, q) α β =
    J i p * W.tensor (p, q) α β * star (J j q)
  ring

/-- On `n` sites, the lifted represented coproduct is the sitewise `J^{\otimes n}`-conjugation
of the active represented coproduct. -/
theorem isometricLift_rep (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1) (n : ℕ) (x : H) :
    (W.isometricLift J hJ).rep n x =
      singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) (W.rep n x) := by
  obtain ⟨X, hX⟩ := exists_trace_mul_eq_ofConv_apply W.virt W.virt_injective x
  have hL := mpoWithBoundary_ofDualRepresentation_eq_weakHopfRep
    (W.isometricLift J hJ).phys W.virt hX n
  have hR := mpoWithBoundary_ofDualRepresentation_eq_weakHopfRep W.phys.toLinearMap W.virt hX n
  change weakHopfRep (W.isometricLift J hJ).phys n x =
    singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) (weakHopfRep W.phys.toLinearMap n x)
  rw [← hL, ← hR]
  change mpoWithBoundary (W.isometricLift J hJ).tensor X n =
    singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) (mpoWithBoundary W.tensor X n)
  rw [W.isometricLift_tensor J hJ, mpoWithBoundary_eq_physCloseN, mpoWithBoundary_eq_physCloseN,
    singleKrausMap_piKronecker_physCloseN]

private theorem piKronecker_isIsometry (J : Matrix (Fin d_enl) (Fin d_act) ℂ)
    (hJ : Jᴴ * J = 1) (n : ℕ) :
    (Matrix.piKronecker fun _ : Fin n ↦ J)ᴴ * (Matrix.piKronecker fun _ : Fin n ↦ J) = 1 := by
  rw [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  simp [hJ, Matrix.piKronecker_one]

/-- On `n` sites, the lifted nonunital average of a `J^{\otimes n}`-conjugated operator equals
the `J^{\otimes n}`-conjugation of the active average. -/
theorem isometricLift_averageMatrix_singleKrausMap (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1)
    (n : ℕ) (P : Matrix (Fin n → Fin d_act) (Fin n → Fin d_act) ℂ) :
    (W.isometricLift J hJ).averageMatrix n
        (singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) P) =
      singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) (W.toNonunital.averageMatrix n P) := by
  let 𝓡 := Coalgebra.Repr.arbitrary ℂ W.integral
  let Jn := Matrix.piKronecker fun _ : Fin n ↦ J
  have hJn : Jnᴴ * Jn = 1 := piKronecker_isIsometry J hJ n
  rw [(W.isometricLift J hJ).averageMatrix_eq_sum 𝓡, W.toNonunital.averageMatrix_eq_sum 𝓡]
  simp only [singleKrausMap_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [W.isometricLift_rep J hJ n, W.isometricLift_rep J hJ n]
  simp only [singleKrausMap_apply, toNonunital_rep]
  change (Jn * W.rep n (𝓡.left i) * Jnᴴ) * (Jn * P * Jnᴴ) *
        (Jn * W.rep n (W.pullThrough (𝓡.right i)) * Jnᴴ) =
      Jn * (W.rep n (𝓡.left i) * P * W.rep n (W.pullThrough (𝓡.right i))) * Jnᴴ
  calc (Jn * W.rep n (𝓡.left i) * Jnᴴ) * (Jn * P * Jnᴴ) *
          (Jn * W.rep n (W.pullThrough (𝓡.right i)) * Jnᴴ)
      = Jn * W.rep n (𝓡.left i) * (Jnᴴ * Jn) * P * (Jnᴴ * Jn) *
          W.rep n (W.pullThrough (𝓡.right i)) * Jnᴴ := by simp only [Matrix.mul_assoc]
    _ = Jn * (W.rep n (𝓡.left i) * P * W.rep n (W.pullThrough (𝓡.right i))) * Jnᴴ := by
        rw [hJn]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- **Exact ambient parent recovery under isometric lifting.**
For any `n > 0` and active support operator `P_act` lifted to `P_enl = J_n P_act J_nᴴ`,
the completed nonunital average of `h_enl = 1 - P_enl` equals `1 - E_enl(P_enl) =
1 - J_n E_act(P_act) J_nᴴ`. In particular, whenever `E_act(P_act) = P_act`, it recovers
`h_enl = 1 - P_enl` verbatim on the enlarged physical space. -/
theorem isometricLift_completedParentMatrix_eq (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1)
    {n : ℕ} (hn : 0 < n) (P_act : Matrix (Fin n → Fin d_act) (Fin n → Fin d_act) ℂ) :
    (W.isometricLift J hJ).completedParentMatrix n
        (1 - singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) P_act) =
      1 - singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J)
        (W.toNonunital.averageMatrix n P_act) := by
  rw [(W.isometricLift J hJ).completedParentMatrix_one_sub hn,
    W.isometricLift_averageMatrix_singleKrausMap J hJ n P_act]

/-- When the active average fixes `P_act`, the completed nonunital average recovers
`h_enl = 1 - J_n P_act J_nᴴ` verbatim. -/
theorem isometricLift_completedParentMatrix_eq_self (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1)
    {n : ℕ} (hn : 0 < n) {P_act : Matrix (Fin n → Fin d_act) (Fin n → Fin d_act) ℂ}
    (hfix : W.toNonunital.averageMatrix n P_act = P_act) :
    (W.isometricLift J hJ).completedParentMatrix n
        (1 - singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) P_act) =
      1 - singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) P_act := by
  rw [W.isometricLift_completedParentMatrix_eq J hJ hn P_act, hfix]

end WeakHopfRepresentation

end MPOTensor
