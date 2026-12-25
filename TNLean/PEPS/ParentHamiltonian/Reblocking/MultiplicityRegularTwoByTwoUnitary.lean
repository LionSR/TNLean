/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Reblocking.NonRegularTwoByTwoRigidity
public import TNLean.PEPS.ParentHamiltonian.Reblocking.TwoByTwoTilingGeometry
public import TNLean.PEPS.Tensor.Torus.TorusTwoByTwoBlocking
import QICLean.Algebra.Kronecker.PiKroneckerRange
import TNLean.PEPS.Injectivity.Regular.TwoByTwoTensorIsometry
import TNLean.PEPS.Injectivity.Regular.TorusTwoByTwoTwistedGeometry
import TNLean.PEPS.Injectivity.TorusSector.GInjectiveTorusSectors
import QICLean.Algebra.Unitary.MatrixGramUnitary
import QICLean.Representation.Character.TensorProduct
import TNLean.PEPS.Injectivity.GInjective.GIsometricSupportCoordinates

/-!
# Depth-1 ambient unitary two-by-two RG for multiplicity-r regular fixed points

By `NonRegularTwoByTwoRigidity`, the exact faithful solutions to `U ⊗ U ≅ U ⊗ 𝟙_m` are precisely
the multiplicity-`r` regular representations `U_r = L_G^{⊕ r}` (`r ≥ 1`) on bond alphabet
`G × Fin r`. This module is the canonical single source of truth for depth-1 ambient unitary
two-by-two renormalization for **every multiplicity `r ≥ 1`** (including the regular case `r = 1`)
and every finite group `G`:

1. **Unconditional ancilla dimension bound:** four-leg `L_G^{⊕ r}`-isometry forces
   `|G|^3 r^4 ≤ |P|` (`IsGIsometric.card_multRegFourLeg_le`) and hence unconditionally
   `|Fin 4 → G × Fin r| = |G|^4 r^4 ≤ |G|^9 r^12 = (|G|^3 r^4)^3 ≤ |P|^3`
   (`IsGIsometric.card_multRegSurplus_le_ancilla`), yielding an explicit embedding
   `ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P)`.
2. **Translation-invariant local block unitary (`exists_localMultRegTwoByTwoAmbientUnitary`):**
   comparing the literal `2 × 2` block Gram matrix (carrying internal-cycle factor `r^4 c^4`)
   with the embedded coarse-plus-surplus Gram matrix (`c / |G|`) yields one square unitary
   `Uloc ∈ U(P^4)` scaling by `√(|G| r^4 c^3)`.
3. **Generic four-valent open-network RG (`multRegOpenNet_renorm`):** uniformly handles any
   four-valent network with open boundary legs and arbitrary bond twists.
4. **All-period (`w, h ≥ 1`) closed twisted torus RG
   (`multRegTwoByTwoRenormUnitary_torus`, `exists_multRegTwoByTwoAmbientUnitary_torus`):** extracts
   `(r |G|)`-dimensional Bell pairs on all `2 w h` coarse bonds for every closure `(g, h)` and
   coherent superposition with exact scale `(√(r^2 |G| c))^{3 w h}`.
5. **Regular (`r = 1`) bridge (`multRegOneEquiv`, `multRegOneSite`, `multRegOneEmb`,
   `twoByTwoEmbeddedBellState`):** identifies four-leg `L_G`-isometric tensors with the `r = 1`
   instance of `L_G^{⊕ r}` for the inhomogeneous, ancilla-Hamiltonian, and semi-regular
   reblocking developments.

Parent ground spaces (`w, h ≥ 2`), open rectangles, and twisted cylinders (`w, h ≥ 1`) are
obtained from these results in `MultiplicityRegularTwoByTwoGeometries`.

**Relation to site-dependent tensors.** `RegularTwoByTwoInhomogeneousUnitary` treats tensors that
vary with the site, for `r = 1` only, by conjugating the translation-invariant theorem of this
module with one-site unitaries. Its block unitaries depend on the site, whereas for one repeated
tensor the block unitary here is the same at every site. Neither statement contains the other; the
common generalization to site-dependent tensors with `r > 1` is not formalized.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Observations 6.5–6.6,
Definition 5.6, Theorem 5.9 (`Papers/1001.3807/paper_v3.tex`, lines 1515–1621, 1818–1915). See
`docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex` and
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix Kronecker InnerProductSpace
namespace TNLean.PEPS

section MultiplicityRegularLocalUnitary
variable {G P : Type*} [Group G] [Fintype G] {r : ℕ} [NeZero r]

/-- Left `G`-translation on `G × Fin r`: `g • (a, k) = (g * a, k)`. Source: SCP10, Obs. 6.6. -/
def multRegAct (g : G) (x : G × Fin r) : G × Fin r := (g * x.1, x.2)

/-- Simultaneous left `G`-translation on pairs in `(G × Fin r) × (G × Fin r)`. SCP10, Obs. 6.6. -/
def multRegPairAct (g : G) (p : (G × Fin r) × (G × Fin r)) : (G × Fin r) × (G × Fin r) :=
  (multRegAct g p.1, multRegAct g p.2)

/-- Simultaneous left `G`-translation on `ι`-indexed legs carrying `G × Fin r`. SCP10, Obs. 6.6. -/
def multRegLegRep (G : Type*) [Group G] (r : ℕ) (ι : Type*) :
    Representation ℂ G ((ι → G × Fin r) → ℂ) where
  toFun g :=
    { toFun := fun x η ↦ x (fun i ↦ (g⁻¹ * (η i).1, (η i).2))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext x η; simp
  map_mul' g h := by ext x η; simp [mul_assoc]

/-- Physical coefficient map of a site with `ι`-indexed legs carrying `G × Fin r`. -/
def multRegSiteMap {ι : Type*} [Fintype ι] [DecidableEq ι] (a : (ι → G × Fin r) → P → ℂ) :
    ((ι → G × Fin r) → ℂ) →ₗ[ℂ] (P → ℂ) :=
  Matrix.mulVecLin fun s η ↦ a η s

omit [NeZero r] in
/-- Local four-leg `L_G^{⊕ r}`-isometry forces `|G|^3 * r^4 ≤ |P|`. Source: SCP10, Def. 6.1. -/
theorem IsGIsometric.card_multRegFourLeg_le [Fintype P] {a : (Fin 4 → G × Fin r) → P → ℂ}
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    Fintype.card G ^ 3 * r ^ 4 ≤ Fintype.card P := by
  let ι : (((Fin 3 → G) × (Fin 4 → Fin r)) → ℂ) →ₗ[ℂ] ((Fin 4 → G × Fin r) → ℂ) :=
    { toFun := fun x η ↦ x (fun i : Fin 3 ↦ (η 0).1⁻¹ * (η i.succ).1, fun j ↦ (η j).2)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinv (x : ((Fin 3 → G) × (Fin 4 → Fin r)) → ℂ) :
      ι x ∈ (multRegLegRep G r (Fin 4)).invariants := fun g ↦ funext fun η ↦ by
    simp only [multRegLegRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      ι, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  have hinj : Function.Injective ((multRegSiteMap a).comp ι) :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦ funext fun ⟨t, k⟩ ↦ by
      let η : Fin 4 → G × Fin r := fun j ↦ (Fin.cons (α := fun _ ↦ G) (1 : G) t j, k j)
      simpa [ι, η] using congrFun (ha.injOn_invariants (ι x) (hinv x) hx) η
  simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hinj

/-- Surplus `(r |G|)`-dimensional Bell half-edges fit unconditionally inside three ancilla spins:
`|Fin 4 → G × Fin r| = |G|^4 r^4 ≤ |G|^9 r^12 = (|G|^3 r^4)^3 ≤ |P|^3`. Source: SCP10, Obs. 6.6. -/
theorem IsGIsometric.card_multRegSurplus_le_ancilla [Fintype P] {a : (Fin 4 → G × Fin r) → P → ℂ}
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    Fintype.card (Fin 4 → G × Fin r) ≤ Fintype.card (Fin 3 → P) := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, mul_pow]
  calc Fintype.card G ^ 4 * r ^ 4
      ≤ Fintype.card G ^ 9 * r ^ 12 := Nat.mul_le_mul
        (Nat.pow_le_pow_right Fintype.card_pos (by omega))
        (Nat.pow_le_pow_right NeZero.one_le (by omega))
    _ = (Fintype.card G ^ 3 * r ^ 4) ^ 3 := by ring
    _ ≤ Fintype.card P ^ 3 := Nat.pow_le_pow_left ha.card_multRegFourLeg_le 3

/-- Canonical ancilla embedding `(Fin 4 → G × Fin r) ↪ (Fin 3 → P)` for `L_G^{⊕ r}`-isometric
tensors. Source: SCP10, Observation 6.6. -/
def multRegSurplusAncillaEmb [Fintype P] {a : (Fin 4 → G × Fin r) → P → ℂ}
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    (Fin 4 → G × Fin r) ↪ (Fin 3 → P) :=
  ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb ha.card_multRegSurplus_le_ancilla)).trans
    (Fintype.equivFin _).symm.toEmbedding

omit [NeZero r] in
/-- Local site Gram identity for any four-leg `L_G^{⊕ r}`-isometric tensor. Source: SCP10, 6.1. -/
theorem exists_multRegSiteGram [DecidableEq G] [Fintype P]
    {a : (Fin 4 → G × Fin r) → P → ℂ}
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    ∃ c : ℝ, 0 < c ∧ ∀ η θ : Fin 4 → G × Fin r,
      (∑ s : P, star (a η s) * a θ s) =
        ((c : ℂ) / (Fintype.card G : ℂ)) *
          ∑ g : G, if η = (fun i ↦ multRegAct g (θ i)) then 1 else 0 := by
  classical
  let := Representation.invertibleFintypeCardComplex (G := G)
  have hunit (g : G) (x y : (Fin 4 → G × Fin r) → ℂ) :
      star (multRegLegRep G r (Fin 4) g x) ⬝ᵥ multRegLegRep G r (Fin 4) g y = star x ⬝ᵥ y :=
    (Equiv.piCongrRight fun _ : Fin 4 ↦
      (Equiv.mulLeft g⁻¹).prodCongr (Equiv.refl (Fin r))).sum_comp fun η ↦ star (x η) * y η
  obtain ⟨c, hc, h⟩ := ha.exists_coordinateAdjoint_comp (averageMap_dotProduct_of_unitary _ hunit)
  refine ⟨c, hc, fun η θ ↦ ?_⟩
  have hL : LinearMap.toMatrix' (multRegSiteMap a) = fun s η' ↦ a η' s := by
    ext s η'; rw [LinearMap.toMatrix'_apply]
    change ((Matrix.of fun s η ↦ a η s) *ᵥ Pi.single η' 1) s = a η' s
    rw [Matrix.mulVec_single_one]; rfl
  have hM : LinearMap.toMatrix' (coordinateAdjoint (multRegSiteMap a)) = (fun s η' ↦ a η' s)ᴴ := by
    rw [coordinateAdjoint, hL]; exact Matrix.toMatrix'_mulVecLin _
  have hmat := congrFun (congrFun (congrArg LinearMap.toMatrix' h) η) θ
  simp only [LinearMap.toMatrix'_comp, hM, map_smul, hL, Matrix.smul_apply, smul_eq_mul] at hmat
  change ∑ s : P, star (a η s) * a θ s = _ at hmat
  rw [hmat, LinearMap.toMatrix'_apply, Representation.averageMap_apply_eq_sum]
  simp only [Pi.smul_apply, Finset.sum_apply, multRegLegRep, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, invOf_eq_inv, smul_eq_mul, div_eq_mul_inv,
    mul_assoc]
  congr 2; refine Finset.sum_congr rfl fun g _ ↦ if_congr ?_ rfl rfl
  simp only [funext_iff, Prod.ext_iff, multRegAct]
  exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨inv_mul_eq_iff_eq_mul.mp h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨inv_mul_eq_iff_eq_mul.mpr h1, h2⟩⟩

/-- Literal `2 × 2` blocked tensor matrix for `L_G^{⊕ r}`-isometric tensor `a`. SCP10, Obs. 6.6. -/
def multRegTwoByTwoBlockMatrix (a : (Fin 4 → G × Fin r) → P → ℂ) :
    Matrix (Fin 4 → P) (Fin 4 → (G × Fin r) × (G × Fin r)) ℂ :=
  Matrix.of fun σ α ↦ twoByTwoTensor (fun _ ↦ a) α σ

/-- Original `L_G^{⊕ r}` tensor on site `0` with `(r |G|)`-dimensional surplus labels
`((a₁, k₁), (a₂, k₂)) ↦ (a₁⁻¹ a₂, k₂)` embedded via `ι` in sites `1..3`. Source: SCP10, Obs. 6.6. -/
def multRegTwoByTwoEmbeddedSurplusMatrix [DecidableEq P]
    (a : (Fin 4 → G × Fin r) → P → ℂ) (ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P)) :
    Matrix (Fin 4 → P) (Fin 4 → (G × Fin r) × (G × Fin r)) ℂ :=
  Matrix.of fun σ α ↦ a (fun i ↦ (α i).1) (σ 0) *
    if (fun i : Fin 3 ↦ σ i.succ) = ι (fun i ↦ ((α i).1.1⁻¹ * (α i).2.1, (α i).2.2))
    then 1 else 0

omit [Fintype G] [NeZero r] in
private theorem multRegTwoByTwoSiteLegs_compatible_iff
    (α β : Fin 4 → (G × Fin r) × (G × Fin r)) (x y : Fin 4 → G × Fin r) (q : Fin 4 → G) :
    (∀ i, twoByTwoSiteLegs α x i = fun j ↦ multRegAct (q i) (twoByTwoSiteLegs β y i j)) ↔
      q = (fun _ ↦ q 0) ∧ α = (fun i ↦ multRegPairAct (q 0) (β i)) ∧
        x = (fun i ↦ multRegAct (q 0) (y i)) := by
  constructor
  · intro h
    have h01 : q 0 = q 1 := mul_right_cancel
      ((congrArg Prod.fst (congrFun (h 0) 2)).symm.trans (congrArg Prod.fst (congrFun (h 1) 0)))
    have h12 : q 1 = q 2 := mul_right_cancel
      ((congrArg Prod.fst (congrFun (h 1) 3)).symm.trans (congrArg Prod.fst (congrFun (h 2) 1)))
    have h23 : q 2 = q 3 := mul_right_cancel
      ((congrArg Prod.fst (congrFun (h 2) 0)).symm.trans (congrArg Prod.fst (congrFun (h 3) 2)))
    have hq_at : ∀ i : Fin 4, q i = q 0
      | 0 => rfl | 1 => h01.symm | 2 => (h01.trans h12).symm | 3 => (h01.trans (h12.trans h23)).symm
    have h' (i j : Fin 4) :
        twoByTwoSiteLegs α x i j = multRegAct (q 0) (twoByTwoSiteLegs β y i j) := by
      have hi := congrFun (h i) j; rwa [hq_at i] at hi
    refine ⟨funext hq_at,
      funext (fun | 0 => Prod.ext (h' 3 0) (h' 0 0) | 1 => Prod.ext (h' 0 1) (h' 1 1)
                  | 2 => Prod.ext (h' 2 2) (h' 1 2) | 3 => Prod.ext (h' 3 3) (h' 2 3)),
      funext (fun | 0 => h' 0 3 | 1 => h' 0 2 | 2 => h' 1 3 | 3 => h' 2 0)⟩
  · rintro ⟨hq, rfl, rfl⟩ i; funext j
    have hq_at (k : Fin 4) : q k = q 0 := congrFun hq k
    fin_cases i <;> fin_cases j <;> simp only [twoByTwoSiteLegs, multRegPairAct, Fin.isValue,
      Fin.zero_eta, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, hq_at,
      Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
      Matrix.cons_val]

omit [NeZero r] in
private theorem multRegTwoByTwoBlockMatrix_gram [DecidableEq G] [Fintype P]
    (a : (Fin 4 → G × Fin r) → P → ℂ) (c : ℝ)
    (hlocal : ∀ η θ : Fin 4 → G × Fin r, (∑ s : P, star (a η s) * a θ s) =
      ((c : ℂ) / (Fintype.card G : ℂ)) *
        ∑ g : G, if η = (fun i ↦ multRegAct g (θ i)) then 1 else 0) :
    (multRegTwoByTwoBlockMatrix a)ᴴ * multRegTwoByTwoBlockMatrix a =
      Matrix.of fun α β ↦ (c : ℂ) ^ 4 * (r : ℂ) ^ 4 *
        ∑ g : G, if α = (fun i ↦ multRegPairAct g (β i)) then 1 else 0 := by
  ext α β
  change (∑ σ : Fin 4 → P,
      star (twoByTwoTensor (fun _ ↦ a) α σ) * twoByTwoTensor (fun _ ↦ a) β σ) = _
  rw [twoByTwoTensor_gram_expansion]
  simp_rw [hlocal, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.prod_sum, Fintype.prod_boole, ← Finset.mul_sum,
    multRegTwoByTwoSiteLegs_compatible_iff]
  have hcount : (∑ x : Fin 4 → G × Fin r, ∑ y : Fin 4 → G × Fin r, ∑ q : Fin 4 → G,
      if q = (fun _ ↦ q 0) ∧ α = (fun i ↦ multRegPairAct (q 0) (β i)) ∧
          x = (fun i ↦ multRegAct (q 0) (y i))
      then (1 : ℂ) else 0) = ((Fintype.card G : ℂ) * (r : ℂ)) ^ 4 *
        ∑ g : G, if α = (fun i ↦ multRegPairAct g (β i)) then 1 else 0 := by
    rw [Finset.sum_comm]
    have hy (y : Fin 4 → G × Fin r) :
        (∑ x : Fin 4 → G × Fin r, ∑ q : Fin 4 → G,
          if q = (fun _ ↦ q 0) ∧ α = (fun i ↦ multRegPairAct (q 0) (β i)) ∧
              x = (fun i ↦ multRegAct (q 0) (y i))
          then (1 : ℂ) else 0) =
          ∑ g : G, if α = (fun i ↦ multRegPairAct g (β i)) then 1 else 0 := by
      rw [Finset.sum_comm]
      have hx (q : Fin 4 → G) : (∑ x : Fin 4 → G × Fin r,
          if q = (fun _ ↦ q 0) ∧ α = (fun i ↦ multRegPairAct (q 0) (β i)) ∧
              x = (fun i ↦ multRegAct (q 0) (y i))
          then (1 : ℂ) else 0) =
          if q = (fun _ ↦ q 0) ∧ α = (fun i ↦ multRegPairAct (q 0) (β i)) then 1 else 0 := by
        rw [Finset.sum_eq_single (fun i ↦ multRegAct (q 0) (y i))]
        · simp only [and_true]
        · exact fun _ _ hx ↦ ite_eq_right fun h ↦ hx h.2.2
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      simp_rw [hx]
      have hq (q : Fin 4 → G) :
          (if q = (fun _ ↦ q 0) ∧ α = (fun i ↦ multRegPairAct (q 0) (β i)) then (1 : ℂ) else 0) =
            ∑ g : G, if q = (fun _ ↦ g) ∧ α = (fun i ↦ multRegPairAct g (β i)) then 1 else 0 := by
        symm; refine Fintype.sum_eq_single (q 0) (fun g hg ↦ ?_)
        exact ite_eq_right fun h ↦ hg (congrFun h.1 0).symm
      simp_rw [hq]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ ↦ by
        by_cases hg : α = (fun i ↦ multRegPairAct g (β i)) <;> simp [hg]
    simp only [hy, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul]
  rw [hcount]; change ((c : ℂ) ^ 4 / (Fintype.card G : ℂ) ^ 4) * _ =
    (c : ℂ) ^ 4 * (r : ℂ) ^ 4 * ∑ g : G, if α = (fun i ↦ multRegPairAct g (β i)) then 1 else 0
  rw [mul_pow]
  field_simp [show (Fintype.card G : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

omit [NeZero r] in
/-- Gram matrix of `multRegTwoByTwoEmbeddedSurplusMatrix a ι`. Source: SCP10, Obs. 6.6. -/
theorem multRegTwoByTwoEmbeddedSurplusMatrix_gram [DecidableEq G] [Fintype P]
    [DecidableEq P] (a : (Fin 4 → G × Fin r) → P → ℂ) (ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P))
    (c : ℝ) (hlocal : ∀ η θ : Fin 4 → G × Fin r, (∑ s : P, star (a η s) * a θ s) =
      ((c : ℂ) / (Fintype.card G : ℂ)) *
        ∑ g : G, if η = (fun i ↦ multRegAct g (θ i)) then 1 else 0) :
    (multRegTwoByTwoEmbeddedSurplusMatrix a ι)ᴴ * multRegTwoByTwoEmbeddedSurplusMatrix a ι =
      Matrix.of fun α β ↦ ((c : ℂ) / (Fintype.card G : ℂ)) *
        ∑ g : G, if α = (fun i ↦ multRegPairAct g (β i)) then 1 else 0 := by
  ext α β
  let α₁ : Fin 4 → G × Fin r := fun i ↦ (α i).1
  let β₁ : Fin 4 → G × Fin r := fun i ↦ (β i).1
  let α₂ : Fin 4 → G × Fin r := fun i ↦ ((α i).1.1⁻¹ * (α i).2.1, (α i).2.2)
  let β₂ : Fin 4 → G × Fin r := fun i ↦ ((β i).1.1⁻¹ * (β i).2.1, (β i).2.2)
  change (∑ σ : Fin 4 → P, star (multRegTwoByTwoEmbeddedSurplusMatrix a ι σ α) *
      multRegTwoByTwoEmbeddedSurplusMatrix a ι σ β) = _
  rw [← (twoByTwoBlockSplitEquiv P).symm.sum_comp, Fintype.sum_prod_type]
  have hterm (s : P) : (∑ t : Fin 3 → P,
      star (multRegTwoByTwoEmbeddedSurplusMatrix a ι ((twoByTwoBlockSplitEquiv P).symm (s, t)) α) *
        multRegTwoByTwoEmbeddedSurplusMatrix a ι ((twoByTwoBlockSplitEquiv P).symm (s, t)) β) =
      (star (a α₁ s) * a β₁ s) * if α₂ = β₂ then 1 else 0 := by
    simp only [multRegTwoByTwoEmbeddedSurplusMatrix, twoByTwoBlockSplitEquiv, Matrix.of_apply,
      Equiv.symm_symm, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_eq_single (ι α₂)]
    · by_cases h : α₂ = β₂ <;> simp [α₁, β₁, α₂, β₂, ι.injective.eq_iff, h]
    · intro t _ ht; simp [α₂, ht]
    · simp only [Finset.mem_univ, not_true_eq_false, EmbeddingLike.apply_eq_iff_eq, mul_ite,
        mul_one, mul_zero, RCLike.star_def, ite_eq_right_iff, mul_eq_zero, map_eq_zero,
        IsEmpty.forall_iff]
  simp_rw [hterm, ← Finset.sum_mul, hlocal α₁ β₁, mul_assoc, Finset.sum_mul]
  change _ = ((c : ℂ) / (Fintype.card G : ℂ)) *
    ∑ g : G, if α = (fun i ↦ multRegPairAct g (β i)) then 1 else 0
  congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hiff : α = (fun i ↦ multRegPairAct g (β i)) ↔
      α₁ = (fun i ↦ multRegAct g (β₁ i)) ∧ α₂ = β₂ := by
    constructor
    · intro h; subst h; refine ⟨rfl, funext fun i ↦ Prod.ext ?_ rfl⟩
      simp [α₂, β₂, multRegPairAct, multRegAct, mul_inv_rev, mul_assoc]
    · rintro ⟨h1, h2⟩; funext i
      have hi1 := congrFun h1 i; have hi2 := congrFun h2 i
      have hsnd : (α i).2.2 = (β i).2.2 := by simpa [α₂, β₂] using congrArg Prod.snd hi2
      have hfst1 : (α i).1.1 = g * (β i).1.1 := congrArg Prod.fst hi1
      have hfst2 : (α i).1.1⁻¹ * (α i).2.1 = (β i).1.1⁻¹ * (β i).2.1 := congrArg Prod.fst hi2
      exact Prod.ext hi1 (Prod.ext (by
        calc (α i).2.1 = (α i).1.1 * ((α i).1.1⁻¹ * (α i).2.1) := by rw [mul_inv_cancel_left]
          _ = (α i).1.1 * ((β i).1.1⁻¹ * (β i).2.1) := by rw [hfst2]
          _ = g * (β i).2.1 := by rw [hfst1, mul_assoc, mul_inv_cancel_left]) hsnd)
  by_cases h1 : α₁ = (fun i ↦ multRegAct g (β₁ i)) <;> by_cases h2 : α₂ = β₂ <;>
    simp [hiff, h1, h2]

/-- **Local ambient `2 × 2` block unitary for `L_G^{⊕ r}`:** one square unitary `Uloc ∈ U(P^4)`
transforms `multRegTwoByTwoBlockMatrix a` into `√(|G| r^4 c^3)` times
`multRegTwoByTwoEmbeddedSurplusMatrix a ι`. Source: SCP10, Observation 6.6. -/
theorem exists_localMultRegTwoByTwoAmbientUnitary [Fintype P] [DecidableEq P]
    (a : (Fin 4 → G × Fin r) → P → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a))
    (ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P)) :
    ∃ c : ℝ, 0 < c ∧ ∃ Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ,
      let lam := Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ) ^ 4 * c ^ 3)
      (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) * multRegTwoByTwoBlockMatrix a =
        (lam : ℂ) • multRegTwoByTwoEmbeddedSurplusMatrix a ι ∧
      (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)ᴴ *
        ((lam : ℂ) • multRegTwoByTwoEmbeddedSurplusMatrix a ι) =
        multRegTwoByTwoBlockMatrix a := by
  classical
  obtain ⟨c, hc, hlocal⟩ := exists_multRegSiteGram ha
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  let lam := Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ) ^ 4 * c ^ 3)
  have hGram : ((lam : ℂ) • multRegTwoByTwoEmbeddedSurplusMatrix a ι)ᴴ *
        ((lam : ℂ) • multRegTwoByTwoEmbeddedSurplusMatrix a ι) =
      (multRegTwoByTwoBlockMatrix a)ᴴ * multRegTwoByTwoBlockMatrix a := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, show (lam : ℂ) * (lam : ℂ) =
        (Fintype.card G : ℂ) * (r : ℂ) ^ 4 * (c : ℂ) ^ 3 by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl,
      multRegTwoByTwoEmbeddedSurplusMatrix_gram a ι c hlocal,
      multRegTwoByTwoBlockMatrix_gram a c hlocal]
    ext α β; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    field_simp [show (Fintype.card G : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  obtain ⟨Uloc, hU⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq
    ((lam : ℂ) • multRegTwoByTwoEmbeddedSurplusMatrix a ι) (multRegTwoByTwoBlockMatrix a) hGram
  refine ⟨c, hc, Uloc, hU.symm, ?_⟩
  rw [hU, ← Matrix.mul_assoc, show (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)ᴴ * Uloc = 1 by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Uloc.property,
    Matrix.one_mul]

/-- Multiplicity-`r` regular four-valent network state on `(leg, tw)` with boundary `β`. -/
def multRegOpenNetState {V E B : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (tw : E → G)
    (a : (Fin 4 → G × Fin r) → P → ℂ) (β : B → G × Fin r) : EuclideanSpace ℂ (V → P) :=
  letI : SMul G (G × Fin r) := ⟨multRegAct⟩
  WithLp.toLp 2 fun σ ↦ ∑ η : E → G × Fin r, ∏ v : V, a (openLegConfig leg tw η β v) (σ v)

/-- Unit-normalized embedded `(r |G|)`-dimensional Bell-pair ancilla state on `(leg, B)`. -/
def multRegOpenNetEmbeddedAncilla {V E B : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    [DecidableEq P] (leg : (E × Bool) ⊕ B ≃ V × Fin 4)
    (ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P)) (δ : B → G × Fin r) :
    EuclideanSpace ℂ (V → Fin 3 → P) :=
  letI : SMul G (G × Fin r) := ⟨multRegAct⟩
  WithLp.toLp 2 fun s ↦
    ((Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ)) : ℂ) ^ Fintype.card E)⁻¹ *
      ∑ d : E → G × Fin r, if s = (fun v ↦ ι (openLegConfig leg (fun _ ↦ (1 : G)) d δ v))
        then 1 else 0

/-- Exact positive renormalization scale `(√(|G| r^4 c^3))^{|V|} (√(|G| r))^{|E|}` for
`L_G^{⊕ r}`. Source: SCP10, Observation 6.6. -/
def multRegOpenNetScale (G : Type*) [Fintype G] (r : ℕ) (V E : Type*) [Fintype V] [Fintype E]
    (c : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ) ^ 4 * c ^ 3) ^ Fintype.card V *
    Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ)) ^ Fintype.card E

/-- The multiplicity-`r` renormalization scale is strictly positive for `c > 0`. SCP10, Obs. 6.6. -/
theorem multRegOpenNetScale_pos {V E : Type*} [Fintype V] [Fintype E] {c : ℝ} (hc : 0 < c) :
    0 < multRegOpenNetScale G r V E c := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  exact mul_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) _)
    (pow_pos (Real.sqrt_pos.mpr (by positivity)) _)

/-- Exact orthonormality of the `(r |G|)^{|B|}` embedded ancilla states for `L_G^{⊕ r}`. -/
theorem multRegOpenNetEmbeddedAncilla_inner [DecidableEq G] {V E B : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype B] [Fintype P] [DecidableEq P]
    (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P))
    (δ₁ δ₂ : B → G × Fin r) :
    ⟪multRegOpenNetEmbeddedAncilla leg ι δ₁, multRegOpenNetEmbeddedAncilla leg ι δ₂⟫_ℂ =
      if δ₁ = δ₂ then 1 else 0 := by
  classical
  let instS : SMul G (G × Fin r) := ⟨multRegAct⟩
  let f (d : E → G × Fin r) (δ : B → G × Fin r) : V → Fin 3 → P :=
    fun v ↦ ι (openLegConfig leg (fun _ ↦ (1 : G)) d δ v)
  have hfinj (d₁ d₂ : E → G × Fin r) (δ₁' δ₂' : B → G × Fin r) (h : f d₁ δ₁' = f d₂ δ₂') :
      d₁ = d₂ ∧ δ₁' = δ₂' :=
    have hleg (v : V) (j : Fin 4) := congrFun (ι.injective (congrFun h v)) j
    ⟨funext fun e ↦ by
        simpa [openLegConfig] using hleg (leg (Sum.inl (e, false))).1 (leg (Sum.inl (e, false))).2,
     funext fun b ↦ by simpa [openLegConfig] using hleg (leg (Sum.inr b)).1 (leg (Sum.inr b)).2⟩
  let s : ℂ := ((Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ)) : ℂ) ^ Fintype.card E)⁻¹
  have heq (δ : B → G × Fin r) :
      multRegOpenNetEmbeddedAncilla leg ι δ =
        s • ∑ d : E → G × Fin r, EuclideanSpace.single (f d δ) (1 : ℂ) :=
    WithLp.ofLp_injective 2 <| funext fun q ↦ by
      simp only [multRegOpenNetEmbeddedAncilla, Nat.cast_nonneg, Real.sqrt_mul, Complex.ofReal_mul,
        Finset.sum_boole, EuclideanSpace.single, PiLp.smul_apply, WithLp.ofLp_sum, PiLp.ofLp_single,
        Finset.sum_apply, Pi.single_apply, smul_eq_mul, s, f, instS]
  rw [heq, heq, inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum, orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ))]
  have hcard : starRingEnd ℂ s * s =
      (((Fintype.card G : ℂ) * (r : ℂ)) ^ Fintype.card E)⁻¹ := by
    simp only [s, map_inv₀, map_pow, Complex.conj_ofReal, ← mul_inv, ← mul_pow,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ Fintype.card G * r)]
    push_cast; rfl
  rw [← mul_assoc, hcard]
  by_cases hδ : δ₁ = δ₂
  · subst hδ
    have hcond (d₁ d₂ : E → G × Fin r) : (f d₁ δ₁ = f d₂ δ₁) ↔ d₁ = d₂ :=
      ⟨fun h ↦ (hfinj d₁ d₂ δ₁ δ₁ h).1, fun h ↦ h ▸ rfl⟩
    simp only [hcond, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_mul]
    exact inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero
      ((Nat.cast_ne_zero (R := ℂ)).mpr Fintype.card_ne_zero)
      ((Nat.cast_ne_zero (R := ℂ)).mpr (NeZero.ne r))))
  · rw [Finset.sum_eq_zero fun d₁ _ ↦ Finset.sum_eq_zero fun d₂ _ ↦
      ite_eq_right fun h ↦ (hδ (hfinj d₁ d₂ δ₁ δ₂ h).2).elim, mul_zero,
      ite_eq_right fun h ↦ (hδ h).elim]

/-- **Generic depth-1 ambient unitary renormalization for `L_G^{⊕ r}` on any four-valent network**
(covering periodic/twisted tori, open rectangles, and twisted cylinders uniformly). SCP10, 6.6. -/
theorem multRegOpenNet_renorm {V FV E FE B FB : Type*}
    [Fintype V] [DecidableEq V] [Fintype FV] [DecidableEq FV]
    [Fintype E] [DecidableEq E] [Fintype FE] [DecidableEq FE]
    [Fintype P] [DecidableEq P]
    (legC : (E × Bool) ⊕ B ≃ V × Fin 4) (legF : (FE × Bool) ⊕ FB ≃ FV × Fin 4)
    (tile : V × Fin 4 ≃ FV) (bondEq : (E × Fin 2) ⊕ (V × Fin 4) ≃ FE)
    (twC : E → G) (twF : FE → G)
    (a : (Fin 4 → G × Fin r) → P → ℂ) (ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P))
    (c : ℝ) (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ)
    (hU : (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) * multRegTwoByTwoBlockMatrix a =
      (Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ) ^ 4 * c ^ 3) : ℂ) •
        multRegTwoByTwoEmbeddedSurplusMatrix a ι)
    (β : B → (G × Fin r) × (G × Fin r)) (βf : FB → G × Fin r)
    (hlegs : letI : SMul G (G × Fin r) := ⟨multRegAct⟩
      letI : SMul G ((G × Fin r) × (G × Fin r)) := ⟨multRegPairAct⟩
      ∀ (η : E → (G × Fin r) × (G × Fin r)) (xint : V → Fin 4 → G × Fin r) (v : V) (i j : Fin 4),
        openLegConfig legF twF (openNetBondPackEquiv bondEq (G × Fin r) (η, xint)) βf
          (tile (v, i)) j =
        twoByTwoSiteLegs (openLegConfig legC twC η β v) (xint v) i j) :
    openNetRenormUnitary tile Uloc (multRegOpenNetState legF twF a βf) =
      (multRegOpenNetScale G r V E c : ℂ) •
        physicalStateProduct (multRegOpenNetState legC twC a (Prod.fst ∘ β))
          (multRegOpenNetEmbeddedAncilla legC ι
            fun b ↦ ((β b).1.1⁻¹ * (β b).2.1, (β b).2.2)) := by
  classical
  let inst1 : SMul G (G × Fin r) := ⟨multRegAct⟩
  let inst2 : SMul G ((G × Fin r) × (G × Fin r)) := ⟨multRegPairAct⟩
  let lam := Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ) ^ 4 * c ^ 3)
  let U : Matrix (Fin 4 → P) (Fin 4 → P) ℂ := Uloc
  have hblocked (τ : V → Fin 4 → P) :
      multRegOpenNetState legF twF a βf ((openNetPhysEquiv (P := P) tile).symm τ) =
        ∑ η : E → (G × Fin r) × (G × Fin r),
          ∏ v : V, twoByTwoTensor (fun _ ↦ a) (openLegConfig legC twC η β v) (τ v) := by
    change (∑ ηf : FE → G × Fin r, ∏ p : FV, a (openLegConfig legF twF ηf βf p)
        ((openNetPhysEquiv (P := P) tile).symm τ p)) = _
    rw [← (openNetBondPackEquiv bondEq (G × Fin r)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    change (∑ xint : V → Fin 4 → G × Fin r, _) =
      ∏ v : V, ∑ x : Fin 4 → G × Fin r, ∏ i : Fin 4,
        a (twoByTwoSiteLegs (openLegConfig legC twC η β v) x i) (τ v i)
    rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun xint _ ↦ ?_
    rw [← tile.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show openLegConfig legF twF (openNetBondPackEquiv bondEq (G × Fin r) (η, xint)) βf
        (tile (v, i)) = twoByTwoSiteLegs (openLegConfig legC twC η β v) (xint v) i from
        funext (hlegs η xint v i)]
    simp [openNetPhysEquiv]
  apply WithLp.ofLp_injective 2; funext ⟨σc, s⟩
  rw [openNetRenormUnitary_apply]
  simp_rw [hblocked, Matrix.piKronecker_mulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (η : E → (G × Fin r) × (G × Fin r)) :
      (∑ τ : V → Fin 4 → P, (∏ v : V, U (Fin.cons (σc v) (s v)) (τ v)) *
          ∏ v : V, twoByTwoTensor (fun _ ↦ a) (openLegConfig legC twC η β v) (τ v)) =
        (lam : ℂ) ^ Fintype.card V *
          (∏ v : V, a (fun j ↦ (openLegConfig legC twC η β v j).1) (σc v)) *
          if s = fun v ↦ ι (fun j ↦ ((openLegConfig legC twC η β v j).1.1⁻¹ *
              (openLegConfig legC twC η β v j).2.1, (openLegConfig legC twC η β v j).2.2))
          then 1 else 0 := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum fun (v : V) (τv : Fin 4 → P) ↦ U (Fin.cons (σc v) (s v)) τv *
      twoByTwoTensor (fun _ ↦ a) (openLegConfig legC twC η β v) τv).symm]
    simp_rw [show ∀ v, (∑ τv : Fin 4 → P, U (Fin.cons (σc v) (s v)) τv *
        twoByTwoTensor (fun _ ↦ a) (openLegConfig legC twC η β v) τv) =
      (lam : ℂ) * a (fun j ↦ (openLegConfig legC twC η β v j).1) (σc v) *
        if s v = ι (fun j ↦ ((openLegConfig legC twC η β v j).1.1⁻¹ *
            (openLegConfig legC twC η β v j).2.1, (openLegConfig legC twC η β v j).2.2))
        then 1 else 0 from fun v ↦ by
      simpa only [mul_assoc, Nat.cast_nonneg, Real.sqrt_mul, pow_succ_nonneg, Complex.ofReal_mul,
        mul_ite, mul_one, mul_zero, multRegTwoByTwoBlockMatrix, Matrix.mul_apply, Matrix.of_apply,
        multRegTwoByTwoEmbeddedSurplusMatrix, Fin.isValue, Matrix.smul_apply, Fin.cons_succ,
        Fin.cons_zero, smul_eq_mul, U, lam] using
        congrFun (congrFun hU (Fin.cons (σc v) (s v))) (openLegConfig legC twC η β v),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_boole,
      ← funext_iff]
  let Erel : ((E → G × Fin r) × (E → G × Fin r)) ≃ (E → (G × Fin r) × (G × Fin r)) :=
    { toFun := fun p e ↦ (p.1 e, ((p.1 e).1 * (p.2 e).1, (p.2 e).2))
      invFun := fun q ↦ (fun e ↦ (q e).1, fun e ↦ ((q e).1.1⁻¹ * (q e).2.1, (q e).2.2))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ funext fun _ ↦ Prod.ext rfl (Prod.ext (by simp) rfl) }
  rw [Finset.sum_congr rfl fun η _ ↦ hterm η, ← Erel.sum_comp, Fintype.sum_prod_type]
  have hfst (aE dE : E → G × Fin r) (v : V) :
      (fun j ↦ (openLegConfig legC twC (Erel (aE, dE)) β v j).1) =
        openLegConfig legC twC aE (Prod.fst ∘ β) v := funext fun j ↦ by
    unfold openLegConfig; cases legC.symm (v, j) with
    | inl eb => rcases eb with ⟨_, b⟩; cases b <;> rfl
    | inr _ => rfl
  have hrel (aE dE : E → G × Fin r) (v : V) :
      (fun j ↦ ((openLegConfig legC twC (Erel (aE, dE)) β v j).1.1⁻¹ *
          (openLegConfig legC twC (Erel (aE, dE)) β v j).2.1,
          (openLegConfig legC twC (Erel (aE, dE)) β v j).2.2)) =
        openLegConfig legC (fun _ ↦ (1 : G)) dE
          (fun b ↦ ((β b).1.1⁻¹ * (β b).2.1, (β b).2.2)) v := funext fun j ↦ by
    unfold openLegConfig; cases legC.symm (v, j) with
    | inl eb =>
        rcases eb with ⟨e, b⟩; cases b
        · simp [Erel]
        · change (((twC e * (aE e).1)⁻¹ * (twC e * ((aE e).1 * (dE e).1)), (dE e).2)) =
            (1 * (dE e).1, (dE e).2)
          simp [mul_inv_rev, mul_assoc]
    | inr _ => rfl
  simp_rw [hfst, hrel, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsqrt : (Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ)) : ℂ) ^ Fintype.card E *
      ((Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ)) : ℂ) ^ Fintype.card E)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (NeZero.pos r))))))
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, physicalStateProduct,
    multRegOpenNetState, multRegOpenNetEmbeddedAncilla, multRegOpenNetScale, Complex.ofReal_mul,
    Complex.ofReal_pow, WithLp.ofLp_toLp, lam]
  linear_combination (lam : ℂ) ^ Fintype.card V *
    (∑ aE : E → G × Fin r, ∏ v : V, a (openLegConfig legC twC aE (Prod.fst ∘ β) v) (σc v)) *
    (∑ dE : E → G × Fin r, if s = (fun v ↦ ι (openLegConfig legC (fun _ ↦ (1 : G)) dE
      (fun b ↦ ((β b).1.1⁻¹ * (β b).2.1, (β b).2.2)) v)) then 1 else 0) * hsqrt.symm

end MultiplicityRegularLocalUnitary

/-! ### All-period closed twisted torus ambient unitary RG for `L_G^{⊕ r}` -/

section MultiplicityRegularTorus
variable {G P : Type*} [Group G] [Fintype G] [DecidableEq G] {r : ℕ} [NeZero r]

omit [NeZero r] in
private theorem multiplicityRegularMatrix_apply (g : G) (x y : G × Fin r) :
    multiplicityRegularMatrix G r g x y = if x = multRegAct g y then 1 else 0 := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  change (leftRegularMatrix G g ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) (x1, x2) (y1, y2) = _
  rw [Matrix.kronecker_apply, leftRegularMatrix_apply, Matrix.one_apply]
  simp only [multRegAct, Prod.mk.injEq]
  by_cases h1 : x1 = g * y1 <;> by_cases h2 : x2 = y2 <;> simp [h1, h2]

omit [NeZero r] in
/-- Coordinate equivalence: `multRegLegRep G r (Fin 4)` matches
`torusLegRep (multiplicityRegularMatrix G r)`. Source: SCP10, Observation 6.6. -/
theorem isGIsometric_torusLegRep_of_multRegFourLeg [Fintype P] {a : (Fin 4 → G × Fin r) → P → ℂ}
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    IsGIsometric (torusLegRep (multiplicityRegularMatrix G r))
      (siteMap fun t r' d l ↦ a ![t, r', d, l]) := by
  let E : ((G × Fin r) × (G × Fin r) × (G × Fin r) × (G × Fin r)) ≃ (Fin 4 → G × Fin r) :=
    (finFourArrowEquiv (G × Fin r)).symm
  refine ha.of_coordinateEquiv E (Equiv.refl P) (fun g x ↦ funext fun η ↦ ?_)
    (fun x ↦ funext fun s ↦ ?_)
  · simp only [Function.comp_apply, torusLegRep_apply, Matrix.mulVec, dotProduct, torusLegMatrix,
      torusLegKernel_apply, multiplicityRegularMatrix_apply, multRegLegRep, MonoidHom.coe_mk,
      OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    let θ₀ : (G × Fin r) × (G × Fin r) × (G × Fin r) × (G × Fin r) :=
      (multRegAct g⁻¹ (η 0), multRegAct g⁻¹ (η 1), multRegAct g⁻¹ (η 2), multRegAct g⁻¹ (η 3))
    have hE (f : Fin 4 → G × Fin r) : E.symm f = (f 0, f 1, f 2, f 3) := rfl
    have hcond (u v : G × Fin r) : (u = multRegAct g v) ↔ v = multRegAct g⁻¹ u := by
      simp [multRegAct, Prod.ext_iff, eq_inv_mul_iff_mul_eq, eq_comm]
    rw [hE, Finset.sum_eq_single θ₀]
    · simp [θ₀, multRegAct, hE]
    · intro θ _ hθ; refine mul_eq_zero_of_left ?_ _
      by_contra hne; apply hθ; rcases θ with ⟨t, r', b, l⟩
      simp only [mul_eq_zero, not_or, ite_eq_right_iff, one_ne_zero, imp_false, not_not,
        hcond] at hne
      simp [θ₀, hne]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · change (∑ c, a ![c.1, c.2.1, c.2.2.1, c.2.2.2] s * x c) = ∑ η, a η s * x (E.symm η)
    rw [← E.sum_comp]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [E, finFourArrowEquiv]

omit [NeZero r] in
/-- Native `L_G^{⊕ r}` torus closure equals the closed open-network state. SCP10, Obs. 6.6. -/
theorem torusGClosure_multReg_eq_openNet {w h : ℕ} [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ) (g h' : G) :
    WithLp.toLp 2 (torusGClosure (width := w) (height := h) (multiplicityRegularMatrix G r)
        (fun t r' d l ↦ a ![t, r', d, l]) g h') =
      multRegOpenNetState (multRegTorusLegEquiv w h) (torusClosedTwist w h g h') a Empty.elim := by
  classical
  let instS : SMul G (G × Fin r) := ⟨multRegAct⟩
  apply WithLp.ofLp_injective 2; funext σ
  change torusBondNetwork (fun v c ↦ a ![c.1, c.2.1, c.2.2.1, c.2.2.2] (σ v))
      (torusHorizontalClosure (multiplicityRegularMatrix G r) h')
      (torusVerticalClosure (multiplicityRegularMatrix G r) g) =
    ∑ η : TorusLabelledBond w h → G × Fin r,
      ∏ v : TorusVertex w h, a (openLegConfig (multRegTorusLegEquiv w h)
        (torusClosedTwist w h g h') η Empty.elim v) (σ v)
  let B := TorusVertex w h → (G × Fin r) × (G × Fin r) × (G × Fin r) × (G × Fin r)
  have hterm (β : B) :
      (∏ v : TorusVertex w h,
        torusHorizontalClosure (multiplicityRegularMatrix G r) h' v (β v).2.1 (β v).1 *
        torusVerticalClosure (multiplicityRegularMatrix G r) g v (β v).2.2.2 (β v).2.2.1) =
        if ∀ v, (β v).2.1 = multRegAct (torusClosedTwist w h g h' (v, false)) (β v).1 ∧
                (β v).2.2.2 = multRegAct (torusClosedTwist w h g h' (v, true)) (β v).2.2.1
        then 1 else 0 := by
    have h1 (v : TorusVertex w h) :
        torusHorizontalClosure (multiplicityRegularMatrix G r) h' v (β v).2.1 (β v).1 =
          if (β v).2.1 = multRegAct (torusClosedTwist w h g h' (v, false)) (β v).1
          then 1 else 0 := by
      by_cases hv : v.1 + 1 = 0
      · simp [torusHorizontalClosure, torusClosedTwist, hv, multiplicityRegularMatrix_apply]
      · simp [torusHorizontalClosure, torusClosedTwist, hv,
          ← map_one (multiplicityRegularMatrix G r), multiplicityRegularMatrix_apply]
    have h2 (v : TorusVertex w h) :
        torusVerticalClosure (multiplicityRegularMatrix G r) g v (β v).2.2.2 (β v).2.2.1 =
          if (β v).2.2.2 = multRegAct (torusClosedTwist w h g h' (v, true)) (β v).2.2.1
          then 1 else 0 := by
      by_cases hv : v.2 + 1 = 0
      · simp [torusVerticalClosure, torusClosedTwist, hv, multiplicityRegularMatrix_apply]
      · simp [torusVerticalClosure, torusClosedTwist, hv,
          ← map_one (multiplicityRegularMatrix G r), multiplicityRegularMatrix_apply]
    have hpair (v : TorusVertex w h) :
        torusHorizontalClosure (multiplicityRegularMatrix G r) h' v (β v).2.1 (β v).1 *
          torusVerticalClosure (multiplicityRegularMatrix G r) g v (β v).2.2.2 (β v).2.2.1 =
          if (β v).2.1 = multRegAct (torusClosedTwist w h g h' (v, false)) (β v).1 ∧
              (β v).2.2.2 = multRegAct (torusClosedTwist w h g h' (v, true)) (β v).2.2.1
          then 1 else 0 := by
      rw [h1 v, h2 v, ite_zero_mul_ite_zero, one_mul]
    simp_rw [hpair, Fintype.prod_boole]
  unfold torusBondNetwork; simp_rw [hterm, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun β _ ↦ fun e ↦ if e.2 then (β e.1).2.2.1 else (β e.1).1)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro β₁ h₁ β₂ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    funext v
    have hf : (β₁ v).1 = (β₂ v).1 := by simpa using congrFun heq (v, false)
    have ht : (β₁ v).2.2.1 = (β₂ v).2.2.1 := by simpa using congrFun heq (v, true)
    exact Prod.ext hf (Prod.ext (by rw [(h₁ v).1, (h₂ v).1, hf])
      (Prod.ext ht (by rw [(h₁ v).2, (h₂ v).2, ht])))
  · intro η _
    refine ⟨fun v ↦ (η (v, false), multRegAct (torusClosedTwist w h g h' (v, false)) (η (v, false)),
        η (v, true), multRegAct (torusClosedTwist w h g h' (v, true)) (η (v, true))),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ ⟨rfl, rfl⟩⟩,
      funext fun ⟨_, b⟩ ↦ by cases b <;> rfl⟩
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    refine Finset.prod_congr rfl fun v _ ↦ congrArg (a · (σ v)) ?_
    funext j; fin_cases j
    · exact (hβ v).2
    · rfl
    · rfl
    · exact (hβ (v.1 - 1, v.2)).1

private theorem kitaevPeriodicTilingEquiv_symm_double {w h : ℕ} [NeZero w] [NeZero h]
    (x : ZMod w) (y : ZMod h) :
    kitaevPeriodicTilingEquiv.symm (kitaevDoubleCoordinateEquiv w (x, 1),
      kitaevDoubleCoordinateEquiv h (y, 1)) = ((x, y), 0) ∧
    kitaevPeriodicTilingEquiv.symm (kitaevDoubleCoordinateEquiv w (x, 1),
      kitaevDoubleCoordinateEquiv h (y, 0)) = ((x, y), 1) ∧
    kitaevPeriodicTilingEquiv.symm (kitaevDoubleCoordinateEquiv w (x, 0),
      kitaevDoubleCoordinateEquiv h (y, 0)) = ((x, y), 2) ∧
    kitaevPeriodicTilingEquiv.symm (kitaevDoubleCoordinateEquiv w (x, 0),
      kitaevDoubleCoordinateEquiv h (y, 1)) = ((x, y), 3) :=
  ⟨(Equiv.symm_apply_eq _).mpr rfl, (Equiv.symm_apply_eq _).mpr rfl,
   (Equiv.symm_apply_eq _).mpr rfl, (Equiv.symm_apply_eq _).mpr rfl⟩

/-- **Deterministic all-period (`w, h ≥ 1`) torus ambient unitary renormalization for `L_G^{⊕ r}`:**
any local block unitary `Uloc` intertwining `multRegTwoByTwoBlockMatrix a` with
`multRegTwoByTwoEmbeddedSurplusMatrix a ι` transports every native closure `(g, h')` (forward and
inverse) onto the coarse closure tensored with the unit Bell ancilla `Ω`. Source: SCP10, 6.6. -/
theorem multRegTwoByTwoRenormUnitary_torus [Fintype P] [DecidableEq P]
    {w h : ℕ} [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ) (ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P))
    (c : ℝ) (hc : 0 < c) (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ)
    (hU : (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) * multRegTwoByTwoBlockMatrix a =
      (Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ) ^ 4 * c ^ 3) : ℂ) •
        multRegTwoByTwoEmbeddedSurplusMatrix a ι)
    (g h' : G) :
    let ψf := WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2)
      (multiplicityRegularMatrix G r) (fun t r' d l ↦ a ![t, r', d, l]) g h')
    let ψc := WithLp.toLp 2 (torusGClosure (width := w) (height := h)
      (multiplicityRegularMatrix G r) (fun t r' d l ↦ a ![t, r', d, l]) g h')
    let Uren := openNetRenormUnitary (kitaevPeriodicTilingEquiv (width := w) (height := h)) Uloc
    let Ω := multRegOpenNetEmbeddedAncilla (multRegTorusLegEquiv w h) ι Empty.elim
    let R := multRegOpenNetScale G r (TorusVertex w h) (TorusLabelledBond w h) c
    Uren ψf = (R : ℂ) • physicalStateProduct ψc Ω ∧
      Uren.symm (physicalStateProduct ψc Ω) = (R : ℂ)⁻¹ • ψf := by
  classical
  dsimp only
  let tile := kitaevPeriodicTilingEquiv (width := w) (height := h)
  let Uren := openNetRenormUnitary tile Uloc
  let Ω := multRegOpenNetEmbeddedAncilla (multRegTorusLegEquiv w h) ι Empty.elim
  let R := multRegOpenNetScale G r (TorusVertex w h) (TorusLabelledBond w h) c
  have hRpos : 0 < R := multRegOpenNetScale_pos hc
  have hfwd : Uren (WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2)
        (multiplicityRegularMatrix G r) (fun t r' d l ↦ a ![t, r', d, l]) g h')) =
      (R : ℂ) • physicalStateProduct (WithLp.toLp 2 (torusGClosure (width := w) (height := h)
        (multiplicityRegularMatrix G r) (fun t r' d l ↦ a ![t, r', d, l]) g h')) Ω := by
    rw [torusGClosure_multReg_eq_openNet, torusGClosure_multReg_eq_openNet]
    have hmain := multRegOpenNet_renorm (multRegTorusLegEquiv w h)
      (multRegTorusLegEquiv (w * 2) (h * 2)) tile (torusFineBondEquiv w h)
      (torusClosedTwist w h g h') (torusClosedTwist (w * 2) (h * 2) g h') a ι c Uloc hU
      Empty.elim Empty.elim ?_
    · let e0 : Empty → (G × Fin r) × (G × Fin r) := Empty.elim
      rw [show (Prod.fst ∘ e0) = Empty.elim from funext fun e ↦ e.elim,
        show (fun b : Empty ↦ ((e0 b).1.1⁻¹ * (e0 b).2.1, (e0 b).2.2)) = Empty.elim from
          funext fun e ↦ e.elim] at hmain
      exact hmain
    · intro η xint ⟨x, y⟩ k j
      have hR0 : tile ((x, y), 0) = (kitaevDoubleCoordinateEquiv w (x, 1),
        kitaevDoubleCoordinateEquiv h (y, 1)) := rfl
      have hR1 : tile ((x, y), 1) = (kitaevDoubleCoordinateEquiv w (x, 1),
        kitaevDoubleCoordinateEquiv h (y, 0)) := rfl
      have hR2 : tile ((x, y), 2) = (kitaevDoubleCoordinateEquiv w (x, 0),
        kitaevDoubleCoordinateEquiv h (y, 0)) := rfl
      have hR3 : tile ((x, y), 3) = (kitaevDoubleCoordinateEquiv w (x, 0),
        kitaevDoubleCoordinateEquiv h (y, 1)) := rfl
      have ht0 (n : ℕ) [NeZero n] (u : ZMod n) :
          kitaevDoubleCoordinateEquiv n (u, 0) + 1 ≠ 0 := fun h0 ↦ by
        have h1 : kitaevDoubleCoordinateEquiv n (u, 1) = 0 := by
          rw [← sub_add_cancel (kitaevDoubleCoordinateEquiv n (u, 1)) 1, doubleCoord_sub1, h0]
        have h2 : kitaevDoubleCoordinateEquiv n (0, 0) = 0 := by
          simp only [kitaevDoubleCoordinateEquiv, RingEquiv.toEquiv_eq_coe, Fin.isValue,
            Equiv.trans_apply, Equiv.prodCongr_apply, RingEquiv.coe_coe_toEquiv_symm,
            Equiv.coe_refl, Prod.map_apply, map_zero, id_eq,
            show finProdFinEquiv ((0 : Fin n), (0 : Fin 2)) = 0 from
              Fin.ext (by simp [finProdFinEquiv]),
            EquivLike.coe_coe]
        exact one_ne_zero (congrArg Prod.snd
          ((kitaevDoubleCoordinateEquiv n).injective (h1.trans h2.symm)))
      fin_cases k <;> fin_cases j <;>
        simp only [openLegConfig, multRegTorusLegEquiv, Fin.isValue, Equiv.symm_mk, Fin.zero_eta,
          hR0, Equiv.coe_fn_mk, HSMul.hSMul, SMul.smul, multRegAct, torusClosedTwist,
          kitaevDoubleCoordinateEquiv_seam, true_and, openNetBondPackEquiv, torusFineBondEquiv,
          kitaevPeriodicTilingEquiv_symm_double, one_ne_zero, ↓reduceIte, ite_mul, one_mul,
          twoByTwoSiteLegs, multRegPairAct, sub_add_cancel, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
          doubleCoord_sub1, Matrix.cons_val, ht0, Prod.mk.eta, hR1, doubleCoord_sub0, hR2, hR3]
  exact ⟨hfwd, Uren.injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hfwd, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), one_smul]⟩

/-- **All-period (`w, h ≥ 1`) torus ambient unitary renormalization for every faithful fixed point
`L_G^{⊕ r}` (`r ≥ 1`):** one translation-invariant local block unitary `Uloc ∈ U(P^4)` gives a
unitary depth-1 matrix `Uamb = ⨂_v Uloc` extracting `(r |G|)`-dimensional Bell pairs on all
`2 w h` coarse bonds for every closure `(g, h')` (forward and inverse, unnormalized and normalized)
and every coherent superposition, with exact closed-form scale `(√(r^2 |G| c))^{3 w h}`.
Source: SCP10, Observations 6.5–6.6, Definition 5.6, Theorem 5.9. -/
theorem exists_multRegTwoByTwoAmbientUnitary_torus [Fintype P] [DecidableEq P]
    {w h : ℕ} [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    let ψf := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2)
      (multiplicityRegularMatrix G r) (fun t r' d l ↦ a ![t, r', d, l]) g h')
    let ψc := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w) (height := h)
      (multiplicityRegularMatrix G r) (fun t r' d l ↦ a ![t, r', d, l]) g h')
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ,
        let tile := kitaevPeriodicTilingEquiv (width := w) (height := h)
        let Uamb := openNetAmbientMatrix (P := P) tile
          (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)
        let Uren := openNetRenormUnitary tile Uloc
        let Ω := multRegOpenNetEmbeddedAncilla (multRegTorusLegEquiv w h) ι Empty.elim
        let R := multRegOpenNetScale G r (TorusVertex w h) (TorusLabelledBond w h) c
        (Uambᴴ * Uamb = 1 ∧ Uamb * Uambᴴ = 1) ∧ ‖Ω‖ = 1 ∧
          R = Real.sqrt ((r : ℝ) ^ 2 * (Fintype.card G : ℝ) * c) ^ (3 * (w * h)) ∧
          (∀ g h', ψf g h' ≠ 0 ∧ ψc g h' ≠ 0 ∧
            Uren (ψf g h') = (R : ℂ) • physicalStateProduct (ψc g h') Ω ∧
            Uren.symm (physicalStateProduct (ψc g h') Ω) = (R : ℂ)⁻¹ • ψf g h' ∧
            Uren ((‖ψf g h'‖ : ℂ)⁻¹ • ψf g h') =
              physicalStateProduct ((‖ψc g h'‖ : ℂ)⁻¹ • ψc g h') Ω ∧
            Uren.symm (physicalStateProduct ((‖ψc g h'‖ : ℂ)⁻¹ • ψc g h') Ω) =
              (‖ψf g h'‖ : ℂ)⁻¹ • ψf g h') ∧
          ∀ z : G × G → ℂ,
            let x := ∑ p, z p • ψf p.1 p.2; let y := ∑ p, z p • ψc p.1 p.2
            Uren x = (R : ℂ) • physicalStateProduct y Ω ∧
              Uren.symm (physicalStateProduct y Ω) = (R : ℂ)⁻¹ • x ∧ (x ≠ 0 ↔ y ≠ 0) ∧
              Uren ((‖x‖ : ℂ)⁻¹ • x) = physicalStateProduct ((‖y‖ : ℂ)⁻¹ • y) Ω := by
  classical
  dsimp only
  let ψf := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2)
    (multiplicityRegularMatrix G r) (fun t r' d l ↦ a ![t, r', d, l]) g h')
  let ψc := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w) (height := h)
    (multiplicityRegularMatrix G r) (fun t r' d l ↦ a ![t, r', d, l]) g h')
  let ι := multRegSurplusAncillaEmb ha
  obtain ⟨c, hc, Uloc, hU, _⟩ := exists_localMultRegTwoByTwoAmbientUnitary a ha ι
  let tile := kitaevPeriodicTilingEquiv (width := w) (height := h)
  let Uren := openNetRenormUnitary tile Uloc
  let Ω := multRegOpenNetEmbeddedAncilla (multRegTorusLegEquiv w h) ι Empty.elim
  let R := multRegOpenNetScale G r (TorusVertex w h) (TorusLabelledBond w h) c
  have hUamb := openNetAmbientMatrix_mem_unitaryGroup (P := P) tile Uloc
  have hω : ‖Ω‖ = 1 := by
    have hsq : ‖Ω‖ ^ 2 = 1 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        multRegOpenNetEmbeddedAncilla_inner]; simp
    nlinarith only [hsq, norm_nonneg Ω]
  have hRpos : 0 < R := multRegOpenNetScale_pos hc
  have hRpow : R = Real.sqrt ((r : ℝ) ^ 2 * (Fintype.card G : ℝ) * c) ^ (3 * (w * h)) := by
    have hV : Fintype.card (TorusVertex w h) = w * h := by simp [TorusVertex, ZMod.card]
    have hE : Fintype.card (TorusLabelledBond w h) = 2 * (w * h) := by
      simp [TorusLabelledBond, TorusVertex, ZMod.card, mul_comm]
    have hbase : Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ) ^ 4 * c ^ 3) *
        Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ)) ^ 2 =
        Real.sqrt ((r : ℝ) ^ 2 * (Fintype.card G : ℝ) * c) ^ 3 := by
      rw [Real.sq_sqrt (by positivity)]
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm 3 2, pow_mul,
        Real.sq_sqrt (by positivity)]; ring
    unfold R multRegOpenNetScale
    rw [hV, hE, pow_mul (Real.sqrt _) 2, ← mul_pow, hbase, ← pow_mul]
  have hcl (g h' : G) :=
    multRegTwoByTwoRenormUnitary_torus (w := w) (h := h) a ι c hc Uloc hU g h'
  have hne {w' h'' : ℕ} [NeZero w'] [NeZero h''] (g h' : G) :
      WithLp.toLp 2 (torusGClosure (width := w') (height := h'') (multiplicityRegularMatrix G r)
        (fun t r' d l ↦ a ![t, r', d, l]) g h') ≠ 0 := by
    have haInj := (isGIsometric_torusLegRep_of_multRegFourLeg ha).toIsGInjective
    have hLI := haInj.linearIndependent_torusGClosureClass_of_isSemiRegular
      (width := w') (height := h'') (isSemiRegular_multiplicityRegularMatrix G r)
    exact fun h0 ↦ hLI.ne_zero (pairConjugacyClass G (g, h')) (congrArg WithLp.ofLp h0)
  refine ⟨c, hc, ι, Uloc,
    ⟨by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUamb,
     by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUamb⟩,
    hω, hRpow, fun g h' ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨hfwd, hinv⟩ := hcl g h'
    have hnorm := LinearIsometry.normalized_physicalStateProduct Uren.toLinearIsometry
      (ψf g h') (ψc g h') Ω hRpos hω hfwd
    exact ⟨hne g h', hne g h', hfwd, hinv, hnorm,
      Uren.injective (by rw [LinearIsometryEquiv.apply_symm_apply]; exact hnorm.symm)⟩
  · obtain ⟨hcoh, hiff, hcnorm⟩ := LinearIsometry.coherent_physicalStateProduct
      Uren.toLinearIsometry (fun p : G × G ↦ ψf p.1 p.2) (fun p : G × G ↦ ψc p.1 p.2) Ω
      hRpos hω (fun p ↦ (hcl p.1 p.2).1) z
    have hcoh' : Uren (∑ p, z p • ψf p.1 p.2) =
        (R : ℂ) • physicalStateProduct (∑ p, z p • ψc p.1 p.2) Ω := hcoh
    refine ⟨hcoh', Uren.injective ?_, hiff, hcnorm⟩
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hcoh', smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), one_smul]

end MultiplicityRegularTorus

/-! ### Multiplicity-one (`r = 1`) bridge for regular four-leg tensors -/

section RegularMultiplicityOneBridge
variable {G P : Type*}

/-- Canonical identification `G ≃ G × Fin 1` embedding the regular model at `r = 1`. SCP10, 6.6. -/
def multRegOneEquiv (G : Type*) : G ≃ G × Fin 1 where
  toFun g := (g, 0)
  invFun p := p.1
  left_inv _ := rfl
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _)

/-- Lift a regular four-leg tensor `a : (Fin 4 → G) → P → ℂ` to `r = 1`. SCP10, Obs. 6.6. -/
def multRegOneSite (a : (Fin 4 → G) → P → ℂ) : (Fin 4 → G × Fin 1) → P → ℂ :=
  fun η s ↦ a (fun i ↦ (η i).1) s

/-- Lift a surplus embedding `(Fin 4 → G) ↪ (Fin 3 → P)` to `r = 1`. SCP10, Obs. 6.6. -/
def multRegOneEmb (ι : (Fin 4 → G) ↪ (Fin 3 → P)) : (Fin 4 → G × Fin 1) ↪ (Fin 3 → P) where
  toFun η := ι (fun i ↦ (η i).1)
  inj' _ _ h := funext fun i ↦ Prod.ext (congrFun (ι.injective h) i) (Subsingleton.elim _ _)

/-- Closure-independent unit product of `2 w h` coarse-bond Bell pairs embedded locally into
`3 w h` ancilla spins (`r = 1` specialization of `multRegOpenNetEmbeddedAncilla`).
Source: SCP10, Observations 6.5–6.6, lines 1865–1909. -/
abbrev twoByTwoEmbeddedBellState {width height : ℕ} [NeZero width] [NeZero height]
    [Group G] [Fintype G] [DecidableEq P] (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    EuclideanSpace ℂ (TorusVertex width height → Fin 3 → P) :=
  multRegOpenNetEmbeddedAncilla (multRegTorusLegEquiv width height) (multRegOneEmb ι) Empty.elim

/-- `twoByTwoEmbeddedBellState ι` has unit norm for all `width, height ≥ 1`. SCP10, Obs. 6.5. -/
theorem norm_twoByTwoEmbeddedBellState {width height : ℕ} [NeZero width] [NeZero height]
    [Group G] [Fintype G] [Fintype P] [DecidableEq P]
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    ‖twoByTwoEmbeddedBellState (width := width) (height := height) ι‖ = 1 := by
  classical
  have hsq : ‖twoByTwoEmbeddedBellState (width := width) (height := height) ι‖ ^ 2 = 1 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), multRegOpenNetEmbeddedAncilla_inner]; simp
  nlinarith [norm_nonneg (twoByTwoEmbeddedBellState (width := width) (height := height) ι)]

/-- A four-leg regular `G`-isometric tensor lifts to an `L_G^{⊕ 1}`-isometric tensor. SCP10. -/
theorem isGIsometric_multRegOneSite [Group G] [Fintype G] [Fintype P] {a : (Fin 4 → G) → P → ℂ}
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    IsGIsometric (multRegLegRep G 1 (Fin 4)) (multRegSiteMap (multRegOneSite a)) := by
  let E : (Fin 4 → G × Fin 1) ≃ (Fin 4 → G) :=
    ((Equiv.refl (Fin 4)).arrowCongr (multRegOneEquiv G)).symm
  refine ha.of_coordinateEquiv E (Equiv.refl P) (fun g x ↦ funext fun η ↦ ?_)
    (fun x ↦ funext fun s ↦ ?_)
  · simp only [Function.comp_apply, regularLegRepresentation_apply]
    rfl
  · exact (E.symm.sum_comp fun η : Fin 4 → G × Fin 1 ↦ a (fun i ↦ (η i).1) s * x η).symm

/-- Canonical ancilla embedding `(Fin 4 → G) ↪ (Fin 3 → P)` via `r = 1`. SCP10, Obs. 6.6. -/
def regularFourLegSurplusAncillaEmb [Group G] [Fintype G] [Fintype P] {a : (Fin 4 → G) → P → ℂ}
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    (Fin 4 → G) ↪ (Fin 3 → P) :=
  ((Equiv.refl (Fin 4)).arrowCongr (multRegOneEquiv G)).toEmbedding.trans
    (multRegSurplusAncillaEmb (isGIsometric_multRegOneSite ha))

/-- Native torus closures of `multRegOneSite a` equal those of `a` under `leftRegularMatrix G`. -/
theorem torusGClosure_multRegOneSite [Group G] [Fintype G] [DecidableEq G]
    {w h : ℕ} [NeZero w] [NeZero h] (a : (Fin 4 → G) → P → ℂ) (g h' : G) :
    torusGClosure (width := w) (height := h) (multiplicityRegularMatrix G 1)
        (fun t r' d l ↦ multRegOneSite a ![t, r', d, l]) g h' =
      torusGClosure (width := w) (height := h) (leftRegularMatrix G)
        (fun t r' d l ↦ a ![t, r', d, l]) g h' := by
  let eT := Equiv.piCongrRight fun _ : TorusVertex w h ↦
    (multRegOneEquiv G).prodCongr ((multRegOneEquiv G).prodCongr
      ((multRegOneEquiv G).prodCongr (multRegOneEquiv G)))
  funext σ; unfold torusGClosure torusBondNetwork
  rw [← eT.sum_comp]
  refine Finset.sum_congr rfl fun β _ ↦ congrArg₂ (· * ·) (Finset.prod_congr rfl fun v _ ↦ ?_)
    (Finset.prod_congr rfl fun v _ ↦ congrArg (a · (σ v)) (funext fun i ↦ by fin_cases i <;> rfl))
  have hM (k : G) (x y : G) :
      multiplicityRegularMatrix G 1 k (x, (0 : Fin 1)) (y, (0 : Fin 1)) =
        leftRegularMatrix G k x y := by
    simp [multiplicityRegularMatrix_apply, leftRegularMatrix_apply, multRegAct]
  have hH : torusHorizontalClosure (multiplicityRegularMatrix G 1) h' v
      ((eT β v).2.1) ((eT β v).1) =
      torusHorizontalClosure (leftRegularMatrix G) h' v (β v).2.1 (β v).1 := by
    unfold torusHorizontalClosure; split_ifs
    · exact hM h' _ _
    · simp [eT, multRegOneEquiv, Matrix.one_apply]
  have hV : torusVerticalClosure (multiplicityRegularMatrix G 1) g v
      ((eT β v).2.2.2) ((eT β v).2.2.1) =
      torusVerticalClosure (leftRegularMatrix G) g v (β v).2.2.2 (β v).2.2.1 := by
    unfold torusVerticalClosure; split_ifs
    · exact hM g _ _
    · simp [eT, multRegOneEquiv, Matrix.one_apply]
  rw [hH, hV]

/-- Open-network state of `multRegOneSite a` equals the regular open-network sum. SCP10, 6.6. -/
theorem multRegOpenNetState_one [Group G] [Fintype G] {V E B : Type*} [Fintype V] [Fintype E]
    [DecidableEq E] (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (tw : E → G)
    (a : (Fin 4 → G) → P → ℂ) (β : B → G) :
    multRegOpenNetState leg tw (multRegOneSite a) (fun b ↦ (β b, 0)) =
      WithLp.toLp 2 fun σ ↦ ∑ η : E → G, ∏ v : V, a (openLegConfig leg tw η β v) (σ v) := by
  let eE : (E → G) ≃ (E → G × Fin 1) := (Equiv.refl E).arrowCongr (multRegOneEquiv G)
  apply WithLp.ofLp_injective 2; funext σ
  change (∑ η : E → G × Fin 1, _) = _
  rw [← eE.sum_comp]
  refine Finset.sum_congr rfl fun η _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  refine congrArg (a · (σ v)) (funext fun j ↦ ?_)
  unfold openLegConfig; cases leg.symm (v, j) with
  | inl eb => rcases eb with ⟨e, b⟩; cases b <;> rfl
  | inr b => rfl

end RegularMultiplicityOneBridge
end TNLean.PEPS
