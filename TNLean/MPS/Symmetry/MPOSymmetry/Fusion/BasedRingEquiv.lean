/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.BasedRing

/-!
# Universal property and representation equivalences of integer fusion rings

The integer fusion ring `F.Carrier` of a fusion ring `F : FusionRing ι` is freely generated as an
additive group by its distinguished basis `F.basis a = Finsupp.single a 1`, with multiplication
`F.basis a * F.basis b = ∑ c, (F.constants a b c : ℤ) • F.basis c` and unit `F.basis F.unit = 1`.
Consequently any unital ring homomorphism out of `F.Carrier` is uniquely determined by its values
on the basis labels.

This universal property yields canonical equivalences:
* `MPOTensor.FusionRing.liftEquiv`: ring homomorphisms `F.Carrier →+* R` correspond to families in
  a unital ring `R` satisfying the unit and fusion product relations.
* `MPOTensor.FusionRing.characterEquivRingHom`: ring-valued fusion characters correspond to ring
  homomorphisms `F.Carrier →+* R`. Because `MPOTensor.IsFusionCharacter` allows semiring targets,
  the ring-target assumption on `R` is essential here; natural-valued fusion characters correspond
  via `MPOTensor.FusionRing.natCharacterEquivNonnegRingHom` to homomorphisms `F.Carrier →+* ℤ`
  taking nonnegative values on all basis labels.
* `MPOTensor.FusionRing.nimRepEquivRingHom`: unital nonnegative integer representations (carrying
  the explicit unit condition `M F.unit x y = if x = y then 1 else 0`, which is separate from
  `MPOTensor.IsNIMRep`) correspond to ring homomorphisms `F.Carrier →+* Matrix κ κ ℤ` whose basis
  images have nonnegative entries, under the transposed convention `ρ(a)[y, x] = M_{a, x}^y`
  (arXiv:2203.12563, lines 564–565).
* `MPOTensor.FusionRing.regularHom`: the faithful regular representation of `F.Carrier` into
  `Matrix ι ι ℤ`.
-/

@[expose] public section

noncomputable section

namespace MPOTensor.FusionRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Additive coordinates and basis expansion -/

/-- Extraction of the `a`-th basis coefficient as an additive homomorphism. -/
def coeffAddHom (F : FusionRing ι) (a : ι) : F.Carrier →+ ℤ where
  toFun u := u a
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem coeffAddHom_apply (F : FusionRing ι) (a : ι) (u : F.Carrier) :
    F.coeffAddHom a u = u a :=
  rfl

@[simp]
theorem zero_apply (F : FusionRing ι) (a : ι) : (0 : F.Carrier) a = 0 :=
  rfl

@[simp]
theorem add_apply (F : FusionRing ι) (u v : F.Carrier) (a : ι) :
    (u + v : F.Carrier) a = u a + v a :=
  rfl

@[simp]
theorem neg_apply (F : FusionRing ι) (u : F.Carrier) (a : ι) :
    (-u : F.Carrier) a = -(u a) :=
  rfl

@[simp]
theorem sub_apply (F : FusionRing ι) (u v : F.Carrier) (a : ι) :
    (u - v : F.Carrier) a = u a - v a :=
  (F.coeffAddHom a).map_sub u v

@[simp]
theorem zsmul_apply (F : FusionRing ι) (n : ℤ) (u : F.Carrier) (a : ι) :
    (n • u : F.Carrier) a = n * u a :=
  (map_zsmul (F.coeffAddHom a) n u).trans (zsmul_eq_mul (u a) n)

@[simp]
theorem nsmul_apply (F : FusionRing ι) (n : ℕ) (u : F.Carrier) (a : ι) :
    (n • u : F.Carrier) a = (n : ℤ) * u a :=
  (map_nsmul (F.coeffAddHom a) n u).trans (nsmul_eq_mul n (u a))

theorem sum_apply {α : Type*} (F : FusionRing ι) (s : Finset α) (f : α → F.Carrier) (a : ι) :
    (∑ x ∈ s, f x : F.Carrier) a = ∑ x ∈ s, f x a :=
  map_sum (F.coeffAddHom a) f s

@[simp]
theorem basis_apply (F : FusionRing ι) (a b : ι) :
    F.basis a b = if a = b then 1 else 0 :=
  Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)

@[simp]
theorem one_apply (F : FusionRing ι) (a : ι) :
    (1 : F.Carrier) a = if F.unit = a then 1 else 0 :=
  Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)

/-- Multiplication of distinguished basis elements reproduces the fusion structure constants. -/
theorem basis_mul (F : FusionRing ι) (a b : ι) :
    F.basis a * F.basis b = ∑ c, (F.constants a b c : ℤ) • F.basis c := by
  refine Finsupp.ext fun c ↦ ?_
  change (F.basis a * F.basis b).toFun c = (∑ d, (F.constants a b d : ℤ) • F.basis d).toFun c
  rw [F.mul_apply, F.sum_apply]
  simp_rw [F.zsmul_apply, F.basis_apply]
  simp [ite_mul, mul_ite]

/-- Every element of the integer fusion ring expands uniquely in the distinguished basis. -/
theorem eq_sum_basis (F : FusionRing ι) (u : F.Carrier) :
    u = ∑ a, u a • F.basis a := by
  refine Finsupp.ext fun b ↦ ?_
  change u.toFun b = (∑ a, u a • F.basis a).toFun b
  rw [F.sum_apply]
  simp_rw [F.zsmul_apply, F.basis_apply]
  simp

/-! ### Uniqueness and universal property of ring homomorphisms -/

/-- Any ring homomorphism out of `F.Carrier` evaluates on `u` as the integer linear combination of
its values on the distinguished basis. -/
theorem ringHom_apply {F : FusionRing ι} {R : Type*} [Ring R] (φ : F.Carrier →+* R)
    (u : F.Carrier) : φ u = ∑ a, u a • φ (F.basis a) := by
  conv_lhs => rw [F.eq_sum_basis u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ map_zsmul φ (u a) (F.basis a)

/-- Two ring homomorphisms out of `F.Carrier` agreeing on all distinguished basis elements are
equal. -/
theorem ringHom_ext_basis {F : FusionRing ι} {R : Type*} [Ring R] {φ ψ : F.Carrier →+* R}
    (h : ∀ a, φ (F.basis a) = ψ (F.basis a)) : φ = ψ := by
  ext u
  rw [ringHom_apply φ u, ringHom_apply ψ u]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg (u a • ·) (h a)

/-- Every ring homomorphism out of `F.Carrier` is the canonical lift of its restriction to the
distinguished basis. -/
theorem ringHom_eq_lift {F : FusionRing ι} {R : Type*} [Ring R] (φ : F.Carrier →+* R) :
    φ = F.lift (fun a ↦ φ (F.basis a)) (by rw [F.basis_unit, map_one]) (fun a b ↦ by
      rw [← map_mul, F.basis_mul, map_sum]
      exact Finset.sum_congr rfl fun c _ ↦ map_zsmul φ (F.constants a b c : ℤ) (F.basis c)) :=
  ringHom_ext_basis fun a ↦ (F.lift_basis (fun b ↦ φ (F.basis b)) _ _ a).symm

/-- Universal property of the integer fusion ring: ring homomorphisms `F.Carrier →+* R` into any
(possibly noncommutative) unital ring `R` correspond bijectively to families in `R` obeying the
unit and fusion multiplication relations. -/
def liftEquiv (F : FusionRing ι) (R : Type*) [Ring R] :
    { f : ι → R // f F.unit = 1 ∧ ∀ a b, f a * f b = ∑ c, (F.constants a b c : ℤ) • f c } ≃
      (F.Carrier →+* R) where
  toFun f := F.lift f.val f.property.1 f.property.2
  invFun φ := ⟨fun a ↦ φ (F.basis a), by dsimp only; rw [F.basis_unit, map_one], fun a b ↦ by
    dsimp only
    rw [← map_mul, F.basis_mul, map_sum]
    exact Finset.sum_congr rfl fun c _ ↦ map_zsmul φ (F.constants a b c : ℤ) (F.basis c)⟩
  left_inv f := Subtype.ext (funext fun a ↦ F.lift_basis f.val f.property.1 f.property.2 a)
  right_inv _ := ringHom_ext_basis fun a ↦ F.lift_basis _ _ _ a

@[simp]
theorem liftEquiv_apply (F : FusionRing ι) (R : Type*) [Ring R]
    (f : { f : ι → R // f F.unit = 1 ∧ ∀ a b, f a * f b = ∑ c, (F.constants a b c : ℤ) • f c }) :
    F.liftEquiv R f = F.lift f.val f.property.1 f.property.2 :=
  rfl

@[simp]
theorem liftEquiv_symm_apply (F : FusionRing ι) (R : Type*) [Ring R] (φ : F.Carrier →+* R)
    (a : ι) : ((F.liftEquiv R).symm φ).val a = φ (F.basis a) :=
  rfl

/-! ### Fusion characters and ring homomorphisms -/

/-- Restricting a ring homomorphism `F.Carrier →+* R` to the distinguished basis yields a
ring-valued fusion character. -/
theorem isFusionCharacter_of_ringHom {F : FusionRing ι} {R : Type*} [Ring R]
    (φ : F.Carrier →+* R) :
    IsFusionCharacter F.constants F.unit (fun a ↦ φ (F.basis a)) := by
  refine ⟨by dsimp only; rw [F.basis_unit, map_one], fun a b ↦ ?_⟩
  dsimp only
  rw [← map_mul, F.basis_mul, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul R, Int.cast_natCast, smul_eq_mul]

/-- Canonical equivalence between ring-valued fusion characters and unital ring homomorphisms out
of `F.Carrier`. The target must be a `Ring` (unlike `MPOTensor.IsFusionCharacter`, which also
admits semiring targets such as `ℕ`). -/
def characterEquivRingHom (F : FusionRing ι) (R : Type*) [Ring R] :
    { χ : ι → R // IsFusionCharacter F.constants F.unit χ } ≃ (F.Carrier →+* R) where
  toFun χ := F.characterHom χ.val χ.property
  invFun φ := ⟨fun a ↦ φ (F.basis a), isFusionCharacter_of_ringHom φ⟩
  left_inv χ := Subtype.ext (funext fun a ↦ F.characterHom_basis χ.val χ.property a)
  right_inv _ := ringHom_ext_basis fun a ↦ F.characterHom_basis _ _ a

@[simp]
theorem characterEquivRingHom_apply (F : FusionRing ι) (R : Type*) [Ring R]
    (χ : { χ : ι → R // IsFusionCharacter F.constants F.unit χ }) :
    F.characterEquivRingHom R χ = F.characterHom χ.val χ.property :=
  rfl

@[simp]
theorem characterEquivRingHom_symm_apply (F : FusionRing ι) (R : Type*) [Ring R]
    (φ : F.Carrier →+* R) (a : ι) :
    ((F.characterEquivRingHom R).symm φ).val a = φ (F.basis a) :=
  rfl

/-- A natural-valued fusion character casts to an integer-valued fusion character. -/
theorem isFusionCharacter_natCast (F : FusionRing ι) {m : ι → ℕ}
    (hm : IsFusionCharacter F.constants F.unit m) :
    IsFusionCharacter F.constants F.unit (fun a ↦ (m a : ℤ)) :=
  ⟨by dsimp only; exact_mod_cast hm.1, fun a b ↦ by dsimp only; exact_mod_cast hm.2 a b⟩

/-- Canonical equivalence between natural-valued fusion characters and ring homomorphisms
`F.Carrier →+* ℤ` taking nonnegative values on every distinguished basis label. -/
def natCharacterEquivNonnegRingHom (F : FusionRing ι) :
    { m : ι → ℕ // IsFusionCharacter F.constants F.unit m } ≃
      { φ : F.Carrier →+* ℤ // ∀ a, 0 ≤ φ (F.basis a) } where
  toFun m :=
    ⟨F.characterHom (fun a ↦ (m.val a : ℤ)) (F.isFusionCharacter_natCast m.property),
      fun a ↦ by
        rw [F.characterHom_basis]
        exact Int.natCast_nonneg _⟩
  invFun φ :=
    ⟨fun a ↦ (φ.val (F.basis a)).toNat, by
      have hχ := isFusionCharacter_of_ringHom φ.val
      refine ⟨?_, fun a b ↦ ?_⟩
      · dsimp only
        have h1 : φ.val (F.basis F.unit) = 1 := hχ.1
        rw [h1]; rfl
      · dsimp only
        have hcast : ((φ.val (F.basis a)).toNat : ℤ) * ((φ.val (F.basis b)).toNat : ℤ) =
            ∑ c, (F.constants a b c : ℤ) * ((φ.val (F.basis c)).toNat : ℤ) := by
          simp_rw [Int.toNat_of_nonneg (φ.property _)]
          exact hχ.2 a b
        exact_mod_cast hcast⟩
  left_inv m := Subtype.ext (funext fun a ↦ by
    dsimp only
    rw [F.characterHom_basis]
    exact Int.toNat_natCast (m.val a))
  right_inv φ := Subtype.ext (ringHom_ext_basis fun a ↦ by
    rw [F.characterHom_basis]
    exact Int.toNat_of_nonneg (φ.property a))

@[simp]
theorem natCharacterEquivNonnegRingHom_apply_basis (F : FusionRing ι)
    (m : { m : ι → ℕ // IsFusionCharacter F.constants F.unit m }) (a : ι) :
    (F.natCharacterEquivNonnegRingHom m).val (F.basis a) = (m.val a : ℤ) :=
  F.characterHom_basis (fun b ↦ (m.val b : ℤ)) (F.isFusionCharacter_natCast m.property) a

@[simp]
theorem natCharacterEquivNonnegRingHom_symm_apply (F : FusionRing ι)
    (φ : { φ : F.Carrier →+* ℤ // ∀ a, 0 ≤ φ (F.basis a) }) (a : ι) :
    (F.natCharacterEquivNonnegRingHom.symm φ).val a = (φ.val (F.basis a)).toNat :=
  rfl

/-! ### Unital nonnegative integer representations and matrix ring homomorphisms -/

/-- Natural multiplicities extracted from a matrix ring homomorphism under the transposed
convention `M_{a, x}^y = ρ(a)[y, x]`. Source: arXiv:2203.12563, lines 564–565. -/
def nimRepOfRingHom (F : FusionRing ι) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : F.Carrier →+* Matrix κ κ ℤ) (a : ι) (x y : κ) : ℕ :=
  (ρ (F.basis a) y x).toNat

/-- When all basis images have nonnegative integer entries, the transposed integer matrices of
`nimRepOfRingHom` recover `ρ (F.basis a)` identically. -/
theorem nimRepOfRingHom_spec (F : FusionRing ι) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : F.Carrier →+* Matrix κ κ ℤ) (hnn : ∀ a x y, 0 ≤ ρ (F.basis a) y x) (a : ι) :
    ρ (F.basis a) = integerNIMRepMatrix (F.nimRepOfRingHom ρ) a := by
  ext y x
  exact (Int.toNat_of_nonneg (hnn a x y)).symm

/-- A matrix ring homomorphism with nonnegative basis entries restricts to an `IsNIMRep`. -/
theorem isNIMRep_nimRepOfRingHom (F : FusionRing ι) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : F.Carrier →+* Matrix κ κ ℤ) (hnn : ∀ a x y, 0 ≤ ρ (F.basis a) y x) :
    IsNIMRep F.constants (F.nimRepOfRingHom ρ) :=
  isNIMRep_of_ringHom F.constants F.basis F.basis_mul ρ (F.nimRepOfRingHom ρ)
    (F.nimRepOfRingHom_spec ρ hnn)

/-- A unital matrix ring homomorphism with nonnegative basis entries satisfies the unit
multiplicity identity `M_{e, x}^y = δ_{x, y}`. -/
theorem nimRepOfRingHom_unit (F : FusionRing ι) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : F.Carrier →+* Matrix κ κ ℤ) (hnn : ∀ a x y, 0 ≤ ρ (F.basis a) y x) :
    ∀ x y, F.nimRepOfRingHom ρ F.unit x y = if x = y then 1 else 0 :=
  nimRep_unit_of_ringHom F.basis F.unit F.basis_unit ρ (F.nimRepOfRingHom ρ)
    (F.nimRepOfRingHom_spec ρ hnn)

/-- Canonical equivalence between unital nonnegative integer representations (explicitly requiring
`M_{e, x}^y = δ_{x, y}`) and unital ring homomorphisms `F.Carrier →+* Matrix κ κ ℤ` whose basis
images have nonnegative entries, in the transposed matrix convention `ρ(a)[y, x] = M_{a, x}^y`.
Source: arXiv:2203.12563, lines 564–565. -/
def nimRepEquivRingHom (F : FusionRing ι) (κ : Type*) [Fintype κ] [DecidableEq κ] :
    { M : ι → κ → κ → ℕ //
      IsNIMRep F.constants M ∧ ∀ x y, M F.unit x y = if x = y then 1 else 0 } ≃
    { ρ : F.Carrier →+* Matrix κ κ ℤ // ∀ a x y, 0 ≤ ρ (F.basis a) y x } where
  toFun M := ⟨F.nimRepHom M.val M.property.1 M.property.2, F.nimRepHom_basis_nonneg M.val
    M.property.1 M.property.2⟩
  invFun ρ :=
    ⟨F.nimRepOfRingHom ρ.val, F.isNIMRep_nimRepOfRingHom ρ.val ρ.property,
      F.nimRepOfRingHom_unit ρ.val ρ.property⟩
  left_inv M := Subtype.ext (funext fun a ↦ funext fun x ↦ funext fun y ↦ by
    simp only [nimRepOfRingHom, nimRepHom_basis, integerNIMRepMatrix, Int.toNat_natCast])
  right_inv ρ := Subtype.ext (ringHom_ext_basis fun a ↦ by
    rw [F.nimRepHom_basis]
    exact (F.nimRepOfRingHom_spec ρ.val ρ.property a).symm)

@[simp]
theorem nimRepEquivRingHom_apply (F : FusionRing ι) (κ : Type*) [Fintype κ] [DecidableEq κ]
    (M : { M : ι → κ → κ → ℕ //
      IsNIMRep F.constants M ∧ ∀ x y, M F.unit x y = if x = y then 1 else 0 }) :
    (F.nimRepEquivRingHom κ M).val = F.nimRepHom M.val M.property.1 M.property.2 :=
  rfl

@[simp]
theorem nimRepEquivRingHom_symm_apply (F : FusionRing ι) (κ : Type*) [Fintype κ] [DecidableEq κ]
    (ρ : { ρ : F.Carrier →+* Matrix κ κ ℤ // ∀ a x y, 0 ≤ ρ (F.basis a) y x })
    (a : ι) (x y : κ) :
    ((F.nimRepEquivRingHom κ).symm ρ).val a x y = (ρ.val (F.basis a) y x).toNat :=
  rfl

/-! ### The faithful regular representation -/

/-- The left regular representation `F.Carrier →+* Matrix ι ι ℤ`, sending `basis a` to the
matrix with entries `L_a(c, b) = N_{ab}^c`. -/
def regularHom (F : FusionRing ι) : F.Carrier →+* Matrix ι ι ℤ :=
  F.nimRepHom F.constants F.laws.isNIMRep fun x y ↦ by
    simpa only [eq_comm] using (F.laws.isFusionUnit x y).1

@[simp]
theorem regularHom_basis (F : FusionRing ι) (a : ι) :
    F.regularHom (F.basis a) = integerNIMRepMatrix F.constants a :=
  F.nimRepHom_basis _ _ _ a

/-- The regular representation of the integer fusion ring is faithful. -/
theorem regularHom_injective (F : FusionRing ι) : Function.Injective F.regularHom :=
  F.laws.integerNIMRepEval_injective

end MPOTensor.FusionRing
