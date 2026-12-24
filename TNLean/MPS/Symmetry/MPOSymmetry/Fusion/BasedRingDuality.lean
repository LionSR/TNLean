/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.BasedRingEquiv
public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.Basic

/-!
# Duality anti-involution, positivity, and Perron–Frobenius homomorphism on fusion rings

Every fusion ring `F : FusionRing ι` carries a canonical involutive ring anti-automorphism
(`StarRing F.Carrier`) extending `F.basis a ↦ F.basis (F.dual a)` linearly over `ℤ`.
The coefficient of the unit label `F.unit` defines a symmetric trace functional `τ(u) = u F.unit`
satisfying the based-ring positivity axiom of Ostrik and Etingof–Gelaki–Nikshych–Ostrik:
`(star u * v) F.unit = ∑ a, u a * v a` and `(star u * u) F.unit = ∑ a, u a ^ 2 ≥ 0`, with
equality if and only if `u = 0`. In particular, `F.Carrier` is a proper `*`-ring
(`IsProperStar F.Carrier`).

## Main results

* `MPOTensor.FusionRing.instStarRingCarrier`: the duality anti-involution on `F.Carrier`.
* `MPOTensor.FusionRing.star_mul_apply_unit`, `MPOTensor.FusionRing.star_mul_self_apply_unit`,
  `MPOTensor.FusionRing.star_mul_self_apply_unit_nonneg`,
  `MPOTensor.FusionRing.instIsProperStarCarrier`: the positive-definite unit trace pairing.
* `MPOTensor.FusionRing.nimRepHom_map_star_iff`,
  `MPOTensor.FusionRing.dualNimRepEquivStarAlgHom`: unital transpose-dual nonnegative integer
  representations (`MPOTensor.IsTransposeDual`) correspond bijectively to unital `*`-algebra
  homomorphisms `F.Carrier →⋆ₐ[ℤ] Matrix κ κ ℤ` with nonnegative basis entries.
* `MPOTensor.FusionRing.perronFrobeniusDimHom`,
  `MPOTensor.FusionRing.eq_perronFrobeniusDimHom_of_pos`,
  `MPOTensor.FusionRing.existsUnique_pos_real_ringHom`: the Perron–Frobenius dimension is the
  unique real-valued ring homomorphism out of `F.Carrier` that is strictly positive on every
  distinguished basis element, and it is invariant under the duality anti-involution.
-/

@[expose] public section

open scoped Matrix

noncomputable section

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The regular action of a fusion ring is transpose-dual: `N_{a^*, b}^c = N_{a, c}^b`.
This is left Frobenius reciprocity (`MPOTensor.IsFusionRing.frobenius_left`). -/
theorem IsFusionRing.isTransposeDual {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}
    (hN : IsFusionRing N e dual) : IsTransposeDual N dual :=
  fun a x y ↦ (hN.frobenius_left a y x).symm

namespace FusionRing

/-! ### The duality anti-involution (`StarRing`) -/

/-- The duality involution on labels as a permutation of `ι`. -/
def dualPerm (F : FusionRing ι) : Equiv.Perm ι :=
  Function.Involutive.toPerm F.dual F.laws.dual_dual

@[simp]
theorem dualPerm_apply (F : FusionRing ι) (a : ι) : F.dualPerm a = F.dual a :=
  rfl

@[simp]
theorem dualPerm_symm (F : FusionRing ι) : F.dualPerm.symm = F.dualPerm :=
  rfl

instance instStarCarrier (F : FusionRing ι) : Star F.Carrier where
  star u := Finsupp.onFinset Finset.univ (fun a ↦ u (F.dual a)) (by simp)

/-- The `a`-th coefficient of `star u` is the `a*`-th coefficient of `u`. -/
@[simp]
theorem star_apply (F : FusionRing ι) (u : F.Carrier) (a : ι) :
    (star u : F.Carrier) a = u (F.dual a) :=
  rfl

/-- The duality anti-involution acts on basis elements by `star (basis a) = basis (dual a)`. -/
@[simp]
theorem star_basis (F : FusionRing ι) (a : ι) :
    star (F.basis a) = F.basis (F.dual a) := by
  refine Finsupp.ext fun c ↦ ?_
  change (star (F.basis a) : F.Carrier) c = F.basis (F.dual a) c
  simp [basis_apply, F.laws.dual_eq_iff]

instance instStarRingCarrier (F : FusionRing ι) : StarRing F.Carrier where
  star_involutive u := by
    refine Finsupp.ext fun a ↦ ?_
    change (star (star u) : F.Carrier) a = u a
    simp [F.laws.dual_dual]
  star_mul u v := by
    refine Finsupp.ext fun c ↦ ?_
    change (star (u * v) : F.Carrier) c = (star v * star u : F.Carrier) c
    rw [star_apply, F.mul_apply, F.mul_apply]
    have hsum :
        ∑ a, ∑ b, v (F.dual a) * u (F.dual b) * (F.constants a b c : ℤ) =
          ∑ b, ∑ a, v (F.dual (F.dual b)) * u (F.dual (F.dual a)) *
            (F.constants (F.dual b) (F.dual a) c : ℤ) := by
      rw [← Equiv.sum_comp F.dualPerm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact (Equiv.sum_comp F.dualPerm
        (fun a ↦ v (F.dual (F.dual b)) * u (F.dual a) * (F.constants (F.dual b) a c : ℤ))).symm
    change ∑ a, ∑ b, u a * v b * (F.constants a b (F.dual c) : ℤ) =
      ∑ a, ∑ b, v (F.dual a) * u (F.dual b) * (F.constants a b c : ℤ)
    rw [hsum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hanti : F.constants (F.dual b) (F.dual a) c = F.constants a b (F.dual c) := by
      simpa only [F.laws.dual_dual] using F.laws.dual_anti a b (F.dual c)
    rw [F.laws.dual_dual, F.laws.dual_dual, hanti, mul_comm (u a)]
  star_add u v := by
    refine Finsupp.ext fun a ↦ rfl

/-- Under `starRingEquiv : F.Carrier ≃+* F.Carrierᵐᵒᵖ`, each basis element maps to the opposite of
its dual. -/
@[simp]
theorem starRingEquiv_basis (F : FusionRing ι) (a : ι) :
    starRingEquiv (F.basis a) = MulOpposite.op (F.basis (F.dual a)) := by
  change MulOpposite.op (star (F.basis a)) = MulOpposite.op (F.basis (F.dual a))
  rw [F.star_basis]

/-! ### Unit-coefficient trace and based-ring positivity -/

/-- The unit coefficient of a product is the duality pairing `∑_a u_a v_{a*}`. -/
theorem mul_apply_unit (F : FusionRing ι) (u v : F.Carrier) :
    (u * v : F.Carrier) F.unit = ∑ a, u a * v (F.dual a) := by
  rw [F.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [F.laws.apply_unit, mul_ite]

/-- The unit coefficient is a symmetric trace: `(u * v) e = (v * u) e`. -/
theorem mul_apply_unit_comm (F : FusionRing ι) (u v : F.Carrier) :
    (u * v : F.Carrier) F.unit = (v * u : F.Carrier) F.unit := by
  rw [F.mul_apply_unit u v, F.mul_apply_unit v u]
  rw [← Equiv.sum_comp F.dualPerm (fun a ↦ v a * u (F.dual a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [F.laws.dual_dual, mul_comm]

/-- The unit coefficient is invariant under duality: `(star u) e = u e`. -/
@[simp]
theorem star_apply_unit (F : FusionRing ι) (u : F.Carrier) :
    (star u : F.Carrier) F.unit = u F.unit := by
  rw [star_apply, F.laws.dual_unit]

/-- The based-ring inner product `(star u * v) e = ∑_a u_a v_a`: the distinguished basis is
orthonormal with respect to the unit coefficient. -/
theorem star_mul_apply_unit (F : FusionRing ι) (u v : F.Carrier) :
    (star u * v : F.Carrier) F.unit = ∑ a, u a * v a := by
  rw [F.mul_apply_unit]
  rw [← Equiv.sum_comp F.dualPerm (fun a ↦ u a * v a)]
  refine Finset.sum_congr rfl fun a _ ↦ rfl

/-- Right-dual form of the based-ring inner product: `(u * star v) e = ∑_a u_a v_a`. -/
theorem mul_star_apply_unit (F : FusionRing ι) (u v : F.Carrier) :
    (u * star v : F.Carrier) F.unit = ∑ a, u a * v a := by
  rw [F.mul_apply_unit]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [star_apply, F.laws.dual_dual]

/-- The unit coefficient of `star u * u` is the sum of squares of the basis coefficients of `u`. -/
theorem star_mul_self_apply_unit (F : FusionRing ι) (u : F.Carrier) :
    (star u * u : F.Carrier) F.unit = ∑ a, u a ^ 2 := by
  rw [F.star_mul_apply_unit]
  exact Finset.sum_congr rfl fun a _ ↦ (sq (u a)).symm

/-- **Based-ring positivity**: the unit coefficient of `star u * u` is nonnegative. -/
theorem star_mul_self_apply_unit_nonneg (F : FusionRing ι) (u : F.Carrier) :
    0 ≤ (star u * u : F.Carrier) F.unit := by
  rw [F.star_mul_self_apply_unit]
  exact Finset.sum_nonneg fun a _ ↦ sq_nonneg (u a)

/-- **Faithfulness of the based-ring trace**: `(star u * u) e = 0` if and only if `u = 0`. -/
theorem star_mul_self_apply_unit_eq_zero (F : FusionRing ι) (u : F.Carrier) :
    (star u * u : F.Carrier) F.unit = 0 ↔ u = 0 := by
  rw [F.star_mul_self_apply_unit, Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ sq_nonneg (u a))]
  constructor
  · intro h
    refine Finsupp.ext fun a ↦ ?_
    exact sq_eq_zero_iff.mp (h a (Finset.mem_univ a))
  · rintro rfl a _
    simp

/-- Every integer fusion ring is a proper `*`-ring: `star u * u = 0` forces `u = 0`. -/
instance instIsProperStarCarrier (F : FusionRing ι) : IsProperStar F.Carrier where
  eq_zero_of_star_mul_self_eq_zero {u} h := by
    apply (F.star_mul_self_apply_unit_eq_zero u).mp
    rw [h]
    rfl

/-- Structure constants are recovered from the unit trace via `N_{ab}^c = (a b c*)_e`. -/
theorem constants_eq_basis_mul_star_unit (F : FusionRing ι) (a b c : ι) :
    (F.constants a b c : ℤ) = (F.basis a * F.basis b * star (F.basis c) : F.Carrier) F.unit := by
  rw [F.mul_star_apply_unit]
  simp [F.mul_apply, basis_apply, ite_mul, mul_ite]

/-! ### Transpose-dual representations as `*`-homomorphisms -/

/-- A ring homomorphism out of `F.Carrier` preserves `star` if and only if it intertwines `dual`
with `star` on every distinguished basis element. -/
theorem map_star_of_basis {F : FusionRing ι} {R : Type*} [Ring R] [StarRing R]
    (φ : F.Carrier →+* R) (h : ∀ a, φ (F.basis (F.dual a)) = star (φ (F.basis a)))
    (u : F.Carrier) : φ (star u) = star (φ u) := by
  rw [ringHom_apply φ (star u), ringHom_apply φ u, star_sum]
  rw [← Equiv.sum_comp F.dualPerm (fun a ↦ (star u : F.Carrier) a • φ (F.basis a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [dualPerm_apply, star_apply, F.laws.dual_dual, h a, star_zsmul]

/-- A unital NIM-representation homomorphism preserves `star` (matrix transpose) if and only if
its multiplicities are transpose-dual (`M_{a*, x}^y = M_{a, y}^x`). -/
theorem nimRepHom_map_star_iff (F : FusionRing ι) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ι → κ → κ → ℕ) (hM : IsNIMRep F.constants M)
    (hunit : ∀ x y, M F.unit x y = if x = y then 1 else 0) :
    (∀ u, F.nimRepHom M hM hunit (star u) = star (F.nimRepHom M hM hunit u)) ↔
      IsTransposeDual M F.dual := by
  constructor
  · intro hstar a x y
    have h := congrArg (fun A : Matrix κ κ ℤ ↦ A y x) (hstar (F.basis a))
    rw [F.star_basis, F.nimRepHom_basis, F.nimRepHom_basis] at h
    have hcast : (M (F.dual a) x y : ℤ) = (M a y x : ℤ) := by
      simpa [integerNIMRepMatrix, Matrix.star_apply] using h
    exact_mod_cast hcast
  · intro hdual u
    refine map_star_of_basis (F.nimRepHom M hM hunit) (fun a ↦ ?_) u
    rw [F.nimRepHom_basis, F.nimRepHom_basis]
    ext y x
    simp [integerNIMRepMatrix, Matrix.star_apply, hdual a x y]

/-- The faithful regular representation of a fusion ring is a `*`-homomorphism. -/
theorem regularHom_map_star (F : FusionRing ι) (u : F.Carrier) :
    F.regularHom (star u) = star (F.regularHom u) :=
  (F.nimRepHom_map_star_iff F.constants F.laws.isNIMRep _).mpr F.laws.isTransposeDual u

/-- Canonical equivalence between unital transpose-dual nonnegative integer representations and
unital `*`-algebra homomorphisms `F.Carrier →⋆ₐ[ℤ] Matrix κ κ ℤ` whose basis images have
nonnegative entries. -/
def dualNimRepEquivStarAlgHom (F : FusionRing ι) (κ : Type*) [Fintype κ] [DecidableEq κ] :
    { M : ι → κ → κ → ℕ //
      IsNIMRep F.constants M ∧ (∀ x y, M F.unit x y = if x = y then 1 else 0) ∧
        IsTransposeDual M F.dual } ≃
    { ρ : F.Carrier →⋆ₐ[ℤ] Matrix κ κ ℤ // ∀ a x y, 0 ≤ ρ (F.basis a) y x } where
  toFun M :=
    ⟨{ F.nimRepHom M.val M.property.1 M.property.2.1 with
        commutes' := fun n ↦ by
          change F.nimRepHom M.val M.property.1 M.property.2.1 (n : F.Carrier) = (n : Matrix κ κ ℤ)
          exact map_intCast _ n
        map_star' := (F.nimRepHom_map_star_iff M.val M.property.1 M.property.2.1).mpr
          M.property.2.2 },
      F.nimRepHom_basis_nonneg M.val M.property.1 M.property.2.1⟩
  invFun ρ :=
    ⟨F.nimRepOfRingHom ρ.val.toRingHom,
      F.isNIMRep_nimRepOfRingHom ρ.val.toRingHom ρ.property,
      F.nimRepOfRingHom_unit ρ.val.toRingHom ρ.property,
      fun a x y ↦ by
        have h := congrArg (fun A : Matrix κ κ ℤ ↦ A y x) (map_star ρ.val (F.basis a))
        rw [F.star_basis] at h
        have h1 : (F.nimRepOfRingHom ρ.val.toRingHom (F.dual a) x y : ℤ) =
            ρ.val (F.basis (F.dual a)) y x := Int.toNat_of_nonneg (ρ.property (F.dual a) x y)
        have h2 : (F.nimRepOfRingHom ρ.val.toRingHom a y x : ℤ) =
            ρ.val (F.basis a) x y := Int.toNat_of_nonneg (ρ.property a y x)
        have hcast : (F.nimRepOfRingHom ρ.val.toRingHom (F.dual a) x y : ℤ) =
            (F.nimRepOfRingHom ρ.val.toRingHom a y x : ℤ) := by
          rw [h1, h2, h]
          simp [Matrix.star_apply]
        exact_mod_cast hcast⟩
  left_inv M := Subtype.ext (funext fun a ↦ funext fun x ↦ funext fun y ↦ by
    simp [nimRepOfRingHom, integerNIMRepMatrix])
  right_inv ρ := Subtype.ext (by
    have hring : F.nimRepHom (F.nimRepOfRingHom ρ.val.toRingHom)
        (F.isNIMRep_nimRepOfRingHom ρ.val.toRingHom ρ.property)
        (F.nimRepOfRingHom_unit ρ.val.toRingHom ρ.property) = ρ.val.toRingHom :=
      ringHom_ext_basis fun a ↦ by
        rw [F.nimRepHom_basis]
        exact (F.nimRepOfRingHom_spec ρ.val.toRingHom ρ.property a).symm
    exact StarAlgHom.ext fun u ↦ congrArg (fun f : F.Carrier →+* Matrix κ κ ℤ ↦ f u) hring)

@[simp]
theorem dualNimRepEquivStarAlgHom_apply_basis (F : FusionRing ι) (κ : Type*)
    [Fintype κ] [DecidableEq κ]
    (M : { M : ι → κ → κ → ℕ //
      IsNIMRep F.constants M ∧ (∀ x y, M F.unit x y = if x = y then 1 else 0) ∧
        IsTransposeDual M F.dual }) (a : ι) :
    (F.dualNimRepEquivStarAlgHom κ M).val (F.basis a) = integerNIMRepMatrix M.val a :=
  F.nimRepHom_basis M.val M.property.1 M.property.2.1 a

/-! ### The Perron–Frobenius dimension ring homomorphism -/

/-- The Frobenius–Perron dimension as a unital ring homomorphism `F.Carrier →+* ℝ`. -/
def perronFrobeniusDimHom (F : FusionRing ι) : F.Carrier →+* ℝ :=
  F.characterHom (perronFrobeniusDim F.constants) F.laws.isFusionCharacter_perronFrobeniusDim

@[simp]
theorem perronFrobeniusDimHom_basis (F : FusionRing ι) (a : ι) :
    F.perronFrobeniusDimHom (F.basis a) = perronFrobeniusDim F.constants a :=
  F.characterHom_basis _ _ a

/-- The Perron–Frobenius dimension homomorphism is strictly positive on every basis element. -/
theorem perronFrobeniusDimHom_basis_pos (F : FusionRing ι) (a : ι) :
    0 < F.perronFrobeniusDimHom (F.basis a) := by
  rw [F.perronFrobeniusDimHom_basis]
  exact F.laws.perronFrobeniusDim_pos a

/-- The Perron–Frobenius dimension homomorphism is invariant under the duality anti-involution. -/
theorem perronFrobeniusDimHom_map_star (F : FusionRing ι) (u : F.Carrier) :
    F.perronFrobeniusDimHom (star u) = F.perronFrobeniusDimHom u := by
  simpa using map_star_of_basis F.perronFrobeniusDimHom (fun a ↦ by
    simp [F.laws.perronFrobeniusDim_dual]) u

/-- **Uniqueness of the Perron–Frobenius dimension homomorphism**: any real ring homomorphism
`F.Carrier →+* ℝ` that is strictly positive on every distinguished basis label coincides with
`F.perronFrobeniusDimHom`. -/
theorem eq_perronFrobeniusDimHom_of_pos (F : FusionRing ι) {φ : F.Carrier →+* ℝ}
    (hpos : ∀ a, 0 < φ (F.basis a)) : φ = F.perronFrobeniusDimHom := by
  apply ringHom_ext_basis
  intro a
  rw [F.perronFrobeniusDimHom_basis]
  exact (perronFrobeniusDim_eq_of_isFusionCharacter (isFusionCharacter_of_ringHom φ) hpos a).symm

/-- There is a unique unital ring homomorphism `F.Carrier →+* ℝ` taking strictly positive values on
all distinguished basis labels, namely `F.perronFrobeniusDimHom`. -/
theorem existsUnique_pos_real_ringHom (F : FusionRing ι) :
    ∃! φ : F.Carrier →+* ℝ, ∀ a, 0 < φ (F.basis a) :=
  ⟨F.perronFrobeniusDimHom, F.perronFrobeniusDimHom_basis_pos,
    fun _ hpos ↦ F.eq_perronFrobeniusDimHom_of_pos hpos⟩

end FusionRing

end MPOTensor
