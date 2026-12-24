/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.BasedRingDuality
public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.GroupAction

/-!
# Group fusion rings and Mathlib's `MonoidAlgebra ℤ G`

For a finite group `G`, the group fusion structure constants `N_{g,h}^k = δ_{k, gh}`
(`arXiv:2203.12563`, line 660) with unit `1` and duality `g ↦ g⁻¹` form a fusion ring
`MPOTensor.groupFusionRing G`. Its integer based ring `(groupFusionRing G).Carrier` is canonically
ring-equivalent (`MPOTensor.groupFusionRingEquiv G`) to Mathlib's group ring `MonoidAlgebra ℤ G`,
without installing any competing global `Ring` or `StarRing` instance on `MonoidAlgebra ℤ G`.

Under `groupFusionRingEquiv G`:
* basis singletons `basis g` correspond to `MonoidAlgebra.single g 1`;
* the duality anti-involution `star` corresponds to `MonoidAlgebra.mapDomain Inv.inv`, which maps
  `MonoidAlgebra.single g 1` to `MonoidAlgebra.single g⁻¹ 1` and reverses multiplication;
* group fusion characters into any unital ring `R` correspond to multiplicative homomorphisms
  `G →* R` and to ring homomorphisms `MonoidAlgebra ℤ G →+* R` via `MonoidAlgebra.lift`;
* permutation representations `G →* Equiv.Perm X` (equivalently `MulAction G X`) correspond to
  unital nonnegative integer representations of `groupFusion G` (all of which are automatically
  transpose-dual) and to ring homomorphisms `MonoidAlgebra ℤ G →+* Matrix X X ℤ` with nonnegative
  basis entries, realized by `MonoidAlgebra.lift` of `Matrix.permMatrixHom`.
-/

@[expose] public section

open scoped Matrix

noncomputable section

namespace MPOTensor

/-! ### The group fusion ring -/

/-- The group fusion structure constants `N_{g,h}^k = δ_{k, gh}`.
Source: arXiv:2203.12563, line 660. -/
def groupFusion (G : Type*) [Mul G] [DecidableEq G] (a b c : G) : ℕ :=
  if c = a * b then 1 else 0

@[simp]
theorem groupFusion_apply {G : Type*} [Mul G] [DecidableEq G] (a b c : G) :
    groupFusion G a b c = if c = a * b then 1 else 0 :=
  rfl

/-- The structure constants `N_{g,h}^k = δ_{k, gh}` of a finite group satisfy the fusion-ring
axioms with unit `1` and duality `g ↦ g⁻¹`. Source: arXiv:2203.12563, line 660. -/
theorem isFusionRing_groupFusion (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    IsFusionRing (groupFusion G) 1 Inv.inv where
  assoc a b c f := by
    simp only [groupFusion, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, mul_assoc]
  isFusionUnit b c := by
    simp [groupFusion]
  dual_dual a := inv_inv a
  apply_unit a b := by
    have hiff : (1 : G) = a * b ↔ b = a⁻¹ :=
      ⟨fun h ↦ by rw [← inv_mul_cancel_left a b, ← h, mul_one],
        fun h ↦ by rw [h, mul_inv_cancel]⟩
    simp [groupFusion, hiff]
  dual_anti a b c := by
    have hiff : c⁻¹ = b⁻¹ * a⁻¹ ↔ c = a * b := by
      rw [← mul_inv_rev, inv_inj]
    simp [groupFusion, hiff]

/-- The fusion ring of a finite group `G`, with constants `N_{g,h}^k = δ_{k, gh}`, unit `1`, and
duality `g ↦ g⁻¹`. Source: arXiv:2203.12563, line 660. -/
def groupFusionRing (G : Type*) [Group G] [Fintype G] [DecidableEq G] : FusionRing G where
  constants := groupFusion G
  unit := 1
  dual := Inv.inv
  laws := isFusionRing_groupFusion G

@[simp]
theorem groupFusionRing_constants (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (groupFusionRing G).constants = groupFusion G :=
  rfl

@[simp]
theorem groupFusionRing_unit (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (groupFusionRing G).unit = 1 :=
  rfl

@[simp]
theorem groupFusionRing_dual (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (groupFusionRing G).dual = Inv.inv :=
  rfl

/-! ### Canonical ring equivalence with `MonoidAlgebra ℤ G` -/

/-- Canonical ring equivalence between the integer fusion ring `(groupFusionRing G).Carrier` and
Mathlib's group ring `MonoidAlgebra ℤ G`. -/
def groupFusionRingEquiv (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (groupFusionRing G).Carrier ≃+* MonoidAlgebra ℤ G where
  toFun u := MonoidAlgebra.ofCoeff u
  invFun x := x.coeff
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' u v := by
    ext c
    rw [MonoidAlgebra.coeff_mul]
    have hsum : (MonoidAlgebra.ofCoeff (u : G →₀ ℤ)).coeff.sum
        (fun a r₁ ↦ (MonoidAlgebra.ofCoeff (v : G →₀ ℤ)).coeff.sum
          fun b r₂ ↦ if a * b = c then r₁ * r₂ else 0) =
        ∑ a, ∑ b, if a * b = c then u a * v b else 0 := by
      rw [Finsupp.sum_fintype _ _ (fun a ↦ by simp [Finsupp.sum])]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact Finsupp.sum_fintype _ _ (fun b ↦ by simp)
    rw [hsum]
    change (u * v : (groupFusionRing G).Carrier) c = _
    rw [(groupFusionRing G).mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp [groupFusion, eq_comm]

@[simp]
theorem groupFusionRingEquiv_coeff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (u : (groupFusionRing G).Carrier) (g : G) :
    (groupFusionRingEquiv G u).coeff g = u g :=
  rfl

@[simp]
theorem groupFusionRingEquiv_symm_apply {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (x : MonoidAlgebra ℤ G) (g : G) :
    ((groupFusionRingEquiv G).symm x) g = x.coeff g :=
  rfl

/-- `groupFusionRingEquiv G` intertwines distinguished basis singletons with
`MonoidAlgebra.single g 1`. -/
@[simp]
theorem groupFusionRingEquiv_basis {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    groupFusionRingEquiv G ((groupFusionRing G).basis g) = MonoidAlgebra.single g 1 :=
  rfl

/-- The inverse of `groupFusionRingEquiv G` takes `MonoidAlgebra.single g 1` to the basis
singleton `basis g`. -/
@[simp]
theorem groupFusionRingEquiv_symm_single_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g : G) :
    (groupFusionRingEquiv G).symm (MonoidAlgebra.single g 1) = (groupFusionRing G).basis g :=
  rfl

/-- `groupFusionRingEquiv G` intertwines the fusion-ring duality anti-involution `star` with
`MonoidAlgebra.mapDomain Inv.inv` (`g ↦ g⁻¹`). -/
theorem groupFusionRingEquiv_star {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (u : (groupFusionRing G).Carrier) :
    groupFusionRingEquiv G (star u) =
      MonoidAlgebra.mapDomain Inv.inv (groupFusionRingEquiv G u) := by
  ext g
  have h := Finsupp.mapDomain_apply_of_injective (inv_injective (G := G)) (u : G →₀ ℤ) g⁻¹
  rw [inv_inv] at h
  exact h.symm

/-- On basis elements, `groupFusionRingEquiv G` sends `star (basis g)` to
`MonoidAlgebra.single g⁻¹ 1`. -/
@[simp]
theorem groupFusionRingEquiv_star_basis {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g : G) :
    groupFusionRingEquiv G (star ((groupFusionRing G).basis g)) = MonoidAlgebra.single g⁻¹ 1 := by
  rw [groupFusionRingEquiv_star, groupFusionRingEquiv_basis, MonoidAlgebra.mapDomain_single]

/-- `MonoidAlgebra.mapDomain Inv.inv` reverses multiplication in `MonoidAlgebra ℤ G`, matching the
duality anti-involution on `(groupFusionRing G).Carrier`. -/
theorem monoidAlgebra_mapDomain_inv_mul {G : Type*} [Group G] (x y : MonoidAlgebra ℤ G) :
    MonoidAlgebra.mapDomain Inv.inv (x * y) =
      MonoidAlgebra.mapDomain Inv.inv y * MonoidAlgebra.mapDomain Inv.inv x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    simp [add_mul, mul_add, MonoidAlgebra.mapDomain_add, ih₁, ih₂]
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ =>
      simp [mul_add, add_mul, MonoidAlgebra.mapDomain_add, ih₁, ih₂]
    | single h b =>
      simp [MonoidAlgebra.single_mul_single, mul_inv_rev, mul_comm]

/-! ### Group characters and `MonoidAlgebra` ring homomorphisms -/

/-- Fusion characters of `groupFusion G` in any semiring `R` are precisely monoid homomorphisms
`G →* R`. -/
def groupFusionCharacterEquivMonoidHom (G R : Type*) [Group G] [Fintype G] [DecidableEq G]
    [Semiring R] :
    { χ : G → R // IsFusionCharacter (groupFusion G) 1 χ } ≃ (G →* R) where
  toFun χ :=
    { toFun := χ.val
      map_one' := χ.property.1
      map_mul' := fun a b ↦ by
        have h := χ.property.2 a b
        simpa [groupFusion, ite_mul] using h.symm }
  invFun f :=
    ⟨f, f.map_one, fun a b ↦ by
      simp [groupFusion, ite_mul, map_mul]⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem groupFusionCharacterEquivMonoidHom_apply {G R : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Semiring R]
    (χ : { χ : G → R // IsFusionCharacter (groupFusion G) 1 χ }) (g : G) :
    groupFusionCharacterEquivMonoidHom G R χ g = χ.val g :=
  rfl

/-- Unital ring homomorphisms `MonoidAlgebra ℤ G →+* R` correspond bijectively to monoid
homomorphisms `G →* R` via `MonoidAlgebra.lift`. -/
def monoidAlgebraRingHomEquivMonoidHom (G R : Type*) [Group G] [Ring R] :
    (MonoidAlgebra ℤ G →+* R) ≃ (G →* R) where
  toFun φ :=
    { toFun := fun g ↦ φ (MonoidAlgebra.single g 1)
      map_one' := by rw [← MonoidAlgebra.one_def, map_one]
      map_mul' := fun g h ↦ by
        rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul] }
  invFun f := (MonoidAlgebra.lift ℤ R G f).toRingHom
  left_inv φ := by
    have h : (MonoidAlgebra.lift ℤ R G
        { toFun := fun g ↦ φ (MonoidAlgebra.single g 1)
          map_one' := by rw [← MonoidAlgebra.one_def, map_one]
          map_mul' := fun g h ↦ by
            rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul] }) =
        { φ with
          commutes' := fun n ↦ by
            change φ (algebraMap ℤ (MonoidAlgebra ℤ G) n) = (n : R)
            rw [eq_intCast, map_intCast] } := by
      apply MonoidAlgebra.algHom_ext
      · intro g; simp
      · exact Subsingleton.elim _ _
    exact congrArg AlgHom.toRingHom h
  right_inv f := by
    ext g
    simp

@[simp]
theorem monoidAlgebraRingHomEquivMonoidHom_apply {G R : Type*} [Group G] [Ring R]
    (φ : MonoidAlgebra ℤ G →+* R) (g : G) :
    monoidAlgebraRingHomEquivMonoidHom G R φ g = φ (MonoidAlgebra.single g 1) :=
  rfl

/-- Under `groupFusionRingEquiv G`, lifting a ring-valued group fusion character agrees with
Mathlib's `MonoidAlgebra.lift` of the corresponding monoid homomorphism `G →* R`. -/
theorem groupFusionCharacter_comp_ringEquiv_symm {G R : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Ring R] (χ : G → R) (hχ : IsFusionCharacter (groupFusion G) 1 χ) :
    ((groupFusionRing G).characterHom χ hχ).comp (groupFusionRingEquiv G).symm.toRingHom =
      (MonoidAlgebra.lift ℤ R G (groupFusionCharacterEquivMonoidHom G R ⟨χ, hχ⟩)).toRingHom := by
  apply (monoidAlgebraRingHomEquivMonoidHom G R).injective
  ext g
  rw [monoidAlgebraRingHomEquivMonoidHom_apply, monoidAlgebraRingHomEquivMonoidHom_apply,
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    groupFusionRingEquiv_symm_single_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MonoidAlgebra.lift_single, one_smul, groupFusionCharacterEquivMonoidHom_apply]
  exact (groupFusionRing G).characterHom_basis χ hχ g

/-- Equivalence between ring-valued group fusion characters and ring homomorphisms out of
`MonoidAlgebra ℤ G`, obtained by transporting `FusionRing.characterEquivRingHom` across
`groupFusionRingEquiv G`. -/
def groupFusionCharacterEquivMonoidAlgebraHom (G R : Type*) [Group G] [Fintype G]
    [DecidableEq G] [Ring R] :
    { χ : G → R // IsFusionCharacter (groupFusion G) 1 χ } ≃ (MonoidAlgebra ℤ G →+* R) :=
  (groupFusionCharacterEquivMonoidHom G R).trans (monoidAlgebraRingHomEquivMonoidHom G R).symm

@[simp]
theorem groupFusionCharacterEquivMonoidAlgebraHom_apply {G R : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Ring R] (χ : { χ : G → R // IsFusionCharacter (groupFusion G) 1 χ }) :
    groupFusionCharacterEquivMonoidAlgebraHom G R χ =
      ((groupFusionRing G).characterHom χ.val χ.property).comp
        (groupFusionRingEquiv G).symm.toRingHom :=
  (groupFusionCharacter_comp_ringEquiv_symm χ.val χ.property).symm

/-! ### Permutation representations and `MonoidAlgebra` matrix homomorphisms -/

/-- The nonnegative integer multiplicities `M_{g, x}^y = δ_{y, π(g)(x)}` of a permutation
representation `π : G →* Equiv.Perm X`. Source: arXiv:2203.12563, line 683. -/
def permNIMRep {G X : Type*} [Monoid G] [DecidableEq X] (π : G →* Equiv.Perm X)
    (g : G) (x y : X) : ℕ :=
  if y = π g x then 1 else 0

/-- The transposed integer action matrix of `permNIMRep π` is Mathlib's permutation matrix
`Matrix.permMatrixHom (π g)`. -/
theorem integerNIMRepMatrix_permNIMRep {G X : Type*} [Monoid G] [Fintype X] [DecidableEq X]
    (π : G →* Equiv.Perm X) (g : G) :
    integerNIMRepMatrix (permNIMRep π) g = Matrix.permMatrixHom (π g) := by
  ext y x
  simp [integerNIMRepMatrix, permNIMRep, Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.symm_apply_eq]

/-- Every permutation representation `π : G →* Equiv.Perm X` defines a nonnegative integer
representation of `groupFusion G`. Source: arXiv:2203.12563, line 683. -/
theorem isNIMRep_permNIMRep {G X : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype X]
    [DecidableEq X] (π : G →* Equiv.Perm X) :
    IsNIMRep (groupFusion G) (permNIMRep π) := by
  intro a b x y
  simp only [groupFusion, permNIMRep, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, map_mul, Equiv.Perm.coe_mul, Function.comp_apply]

/-- The identity element of a permutation representation acts by the identity matrix. -/
theorem permNIMRep_unit {G X : Type*} [Group G] [DecidableEq X] (π : G →* Equiv.Perm X)
    (x y : X) : permNIMRep π 1 x y = if x = y then 1 else 0 := by
  simp [permNIMRep, eq_comm]

/-- Every permutation representation is transpose-dual: `M_{g⁻¹, x}^y = M_{g, y}^x`. -/
theorem isTransposeDual_permNIMRep {G X : Type*} [Group G] [DecidableEq X]
    (π : G →* Equiv.Perm X) : IsTransposeDual (permNIMRep π) Inv.inv := by
  intro g x y
  have hiff : y = (π g).symm x ↔ x = π g y := by
    rw [eq_comm, Equiv.symm_apply_eq, eq_comm]
  simp [permNIMRep, map_inv, hiff]

/-- Every unital nonnegative integer representation of a finite group is automatically
transpose-dual, because it is given by permutation matrices. -/
theorem isTransposeDual_of_isNIMRep_groupFusion {G X : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Fintype X] [DecidableEq X] {M : G → X → X → ℕ}
    (hM : IsNIMRep (groupFusion G) M)
    (hunit : ∀ x y, M 1 x y = if x = y then 1 else 0) :
    IsTransposeDual M Inv.inv := by
  have he : ∀ x y, M 1 x y = if y = x then 1 else 0 := fun x y ↦ by
    simpa only [eq_comm] using hunit x y
  have hM' : IsNIMRep (fun g h k : G ↦ if k = g * h then 1 else 0) M := hM
  intro g x y
  rw [hM'.groupPerm_spec he g⁻¹, hM'.groupPerm_spec he g]
  have hinv : hM'.groupPerm he g⁻¹ = (hM'.groupPerm he g)⁻¹ :=
    map_inv (hM'.groupPermHom he) g
  rw [hinv]
  have hiff : y = (hM'.groupPerm he g).symm x ↔ x = hM'.groupPerm he g y := by
    rw [eq_comm, Equiv.symm_apply_eq, eq_comm]
  simp [hiff]

/-- Canonical equivalence between permutation representations `G →* Equiv.Perm X` and unital
nonnegative integer representations of `groupFusion G` on `X`.
Source: arXiv:2203.12563, line 683. -/
def groupPermHomEquivNIMRep (G X : Type*) [Group G] [Fintype G] [DecidableEq G] [Fintype X]
    [DecidableEq X] :
    (G →* Equiv.Perm X) ≃
      { M : G → X → X → ℕ //
        IsNIMRep (groupFusion G) M ∧ ∀ x y, M 1 x y = if x = y then 1 else 0 } where
  toFun π := ⟨permNIMRep π, isNIMRep_permNIMRep π, permNIMRep_unit π⟩
  invFun M :=
    let hM : IsNIMRep (fun g h k : G ↦ if k = g * h then 1 else 0) M.val := M.property.1
    hM.groupPermHom fun x y ↦ by simpa only [eq_comm] using M.property.2 x y
  left_inv π := by
    ext g x
    have hM : IsNIMRep (fun g h k : G ↦ if k = g * h then 1 else 0) (permNIMRep π) :=
      isNIMRep_permNIMRep π
    have he : ∀ a b, permNIMRep π 1 a b = if b = a then 1 else 0 := fun a b ↦ by
      simpa only [eq_comm] using permNIMRep_unit π a b
    exact congrFun (hM.groupPerm_eq_of_coefficients he g (π g) (fun _ _ ↦ rfl)) x
  right_inv M := Subtype.ext (funext fun g ↦ funext fun x ↦ funext fun y ↦ by
    have hM : IsNIMRep (fun g h k : G ↦ if k = g * h then 1 else 0) M.val := M.property.1
    have he : ∀ a b, M.val 1 a b = if b = a then 1 else 0 := fun a b ↦ by
      simpa only [eq_comm] using M.property.2 a b
    exact (hM.groupPerm_spec he g x y).symm)

/-- Under `groupFusionRingEquiv G`, the NIM-representation ring homomorphism of a permutation
representation `π : G →* Equiv.Perm X` agrees with Mathlib's `MonoidAlgebra.lift` of
`Matrix.permMatrixHom.comp π`. -/
theorem groupPermHom_nimRepHom_comp_ringEquiv_symm {G X : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Fintype X] [DecidableEq X] (π : G →* Equiv.Perm X) :
    ((groupFusionRing G).nimRepHom (permNIMRep π) (isNIMRep_permNIMRep π)
      (permNIMRep_unit π)).comp (groupFusionRingEquiv G).symm.toRingHom =
      (MonoidAlgebra.lift ℤ (Matrix X X ℤ) G (Matrix.permMatrixHom.comp π)).toRingHom := by
  apply (monoidAlgebraRingHomEquivMonoidHom G (Matrix X X ℤ)).injective
  ext1 g
  rw [monoidAlgebraRingHomEquivMonoidHom_apply, monoidAlgebraRingHomEquivMonoidHom_apply,
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    groupFusionRingEquiv_symm_single_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply]
  exact ((groupFusionRing G).nimRepHom_basis (permNIMRep π) (isNIMRep_permNIMRep π)
    (permNIMRep_unit π) g).trans (integerNIMRepMatrix_permNIMRep π g)

/-- Canonical equivalence between permutation representations `G →* Equiv.Perm X` and unital ring
homomorphisms `MonoidAlgebra ℤ G →+* Matrix X X ℤ` whose group-element images have nonnegative
entries. -/
def groupPermHomEquivMonoidAlgebraHom (G X : Type*) [Group G] [Fintype G] [DecidableEq G]
    [Fintype X] [DecidableEq X] :
    (G →* Equiv.Perm X) ≃
      { ρ : MonoidAlgebra ℤ G →+* Matrix X X ℤ //
        ∀ g x y, 0 ≤ ρ (MonoidAlgebra.single g 1) y x } :=
  (groupPermHomEquivNIMRep G X).trans <|
    ((groupFusionRing G).nimRepEquivRingHom X).trans
      { toFun := fun ρ ↦
          ⟨ρ.val.comp (groupFusionRingEquiv G).symm.toRingHom, fun g x y ↦ by
            simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
              groupFusionRingEquiv_symm_single_one] using ρ.property g x y⟩
        invFun := fun ρ ↦
          ⟨ρ.val.comp (groupFusionRingEquiv G).toRingHom, fun g x y ↦ by
            simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
              groupFusionRingEquiv_basis] using ρ.property g x y⟩
        left_inv := fun ρ ↦ Subtype.ext (RingHom.ext fun u ↦ by simp)
        right_inv := fun ρ ↦ Subtype.ext (RingHom.ext fun x ↦ by simp) }

@[simp]
theorem groupPermHomEquivMonoidAlgebraHom_apply {G X : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Fintype X] [DecidableEq X] (π : G →* Equiv.Perm X) :
    (groupPermHomEquivMonoidAlgebraHom G X π).val =
      (MonoidAlgebra.lift ℤ (Matrix X X ℤ) G (Matrix.permMatrixHom.comp π)).toRingHom :=
  groupPermHom_nimRepHom_comp_ringEquiv_symm π

/-- Permutation representations on `MonoidAlgebra ℤ G` intertwine the group-inversion
anti-involution `g ↦ g⁻¹` with matrix transpose (`star`). -/
theorem groupPermHom_monoidAlgebra_map_inv {G X : Type*} [Group G] [Fintype X] [DecidableEq X]
    (π : G →* Equiv.Perm X) (u : MonoidAlgebra ℤ G) :
    MonoidAlgebra.lift ℤ (Matrix X X ℤ) G (Matrix.permMatrixHom.comp π)
      (MonoidAlgebra.mapDomain Inv.inv u) =
      star (MonoidAlgebra.lift ℤ (Matrix X X ℤ) G (Matrix.permMatrixHom.comp π) u) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp [MonoidAlgebra.mapDomain_add, map_add, ih₁, ih₂]
  | single g a =>
    simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single,
      MonoidHom.comp_apply, map_inv, Matrix.permMatrixHom_apply, inv_inv,
      star_zsmul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]

end MPOTensor
