/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QICLean.Algebra.Kronecker.PiKronecker
public import TNLean.PEPS.Examples.ToricCode.KitaevNativeGlobalBlocking
public import TNLean.PEPS.Examples.ToricCode.KitaevPhysicalSupportReduction
public import TNLean.PEPS.Injectivity.TorusSector.GInjectiveTorusProjector
public import TNLean.PEPS.Injectivity.TorusSector.RegularTorusSectors
public import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledParentGroundSpace

/-!
# Global twisted-sector checkerboard blocking and depth-1 parity-disentangler tiling

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, §7.1 (lines 2718–2827,
physical RG footnote lines 2772–2776) and Theorems 5.7, 5.9 (lines 1526–1621). On every
`(2w) × (2h)` torus (`w, h ≥ 1`), this module proves:
1. Twisted-sector blocking for all `(g, h) ∈ ℤ₂²` onto the coarse color & quantum-double closures.
2. The depth-1 parity unitary `kitaevGlobalPhysicalParityMatrix ∈ Matrix.unitaryGroup`
   (`⨂_v kitaevPhysicalParity` conjugated by `kitaevPhysicalBlockingMatrix`).
3. Ancilla disentangling `U_phys *ᵥ Ψ_fine(g, h) = Ψ_red(g, h) ⊗ |0⟩^{⊗ wh}`, exact norm scaling
   `2^{wh/2}`, closed-form overlaps `2^{2wh+1} δ`, orthogonality, and 4D linear independence.
4. For `w, h ≥ 2`, isometric ground-space mapping onto `(ker H_coarse) ⊗ ℂ |0⟩^{⊗ wh}` and
   exact orthogonal projector conjugation.

**Scope restriction (binary even-period checkerboard):** Parts 1–3 hold for `w, h ≥ 1`; Part 4
for `w, h ≥ 2`. Odd periods and non-binary `G` remain in
`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace TNLean.PEPS

local notation "G₂" => ToricCodeGroup
local notation "Ureg" => leftRegularMatrix ToricCodeGroup

private theorem matrix_eq_of_mulVec {m n : Type*} [Fintype n]
    {A B : Matrix m n ℂ} (h : ∀ x : n → ℂ, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  ext i j
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun (h (Pi.single j 1)) i

private theorem coordinateInclusion_equiv_isUnitaryBetween {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (Matrix.coordinateInclusion e.toEmbedding).IsUnitaryBetween :=
  ⟨Matrix.coordinateInclusion_isometry _, by
    change Matrix.coordinateInclusion e.toEmbedding *
      (Matrix.coordinateInclusion e.toEmbedding)ᴴ = 1
    rw [Matrix.conjTranspose_coordinateInclusion_equiv]
    simpa [Matrix.conjTranspose_coordinateInclusion_equiv] using
      Matrix.coordinateInclusion_isometry e.symm.toEmbedding⟩

private theorem isIsometry_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι κ ℂ} (hM : M.IsIsometry) (x y : κ → ℂ) :
    star (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]

private theorem norm_sq_toLp_eq_re_dotProduct {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    ‖WithLp.toLp 2 ψ‖ ^ 2 = (star ψ ⬝ᵥ ψ).re := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [dotProduct, Pi.star_apply, Complex.re_sum,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem torusBondNetwork_closure_perm {α : Type*} [Fintype α] [DecidableEq α] {w h : ℕ}
    [NeZero w] [NeZero h] (rep : G₂ →* Matrix α α ℂ) (φ : G₂ → Equiv.Perm α)
    (hrep : ∀ g, rep g = Matrix.permMatrixHom (R := ℂ) (φ g))
    (A : TorusVertex w h → (α × α × α × α) → ℂ) (g k : G₂) :
    torusBondNetwork A (torusHorizontalClosure rep k) (torusVerticalClosure rep g) =
      ∑ hb, ∑ vb, ∏ v, A v (torusPermutationSiteLabels
        (fun q => φ (torusHorizontalClosureElement k q))
        (fun q => φ (torusVerticalClosureElement g q)) hb vb v) := by
  rw [show torusHorizontalClosure rep k = fun v => Matrix.permMatrixHom (R := ℂ)
        (φ (torusHorizontalClosureElement k v)) from funext fun v => by
          rw [torusHorizontalClosure_eq_map_element, hrep],
    show torusVerticalClosure rep g = fun v => Matrix.permMatrixHom (R := ℂ)
        (φ (torusVerticalClosureElement g v)) from funext fun v => by
          rw [torusVerticalClosure_eq_map_element, hrep], torusBondNetwork_perm]

/-! ### Site-level color tensors, support isometry, and `G`-isometry -/

section SiteLevel

/-- Additive-shift representation of `ToricCodeGroup` on `KitaevBit`. Source: SCP10, §7.1. -/
def kitaevBitShiftRep : G₂ →* Matrix KitaevBit KitaevBit ℂ where
  toFun g := Matrix.permMatrixHom (R := ℂ) (Equiv.addLeft (Multiplicative.toAdd g))
  map_one' := by
    rw [show Equiv.addLeft (Multiplicative.toAdd (1 : G₂)) = 1 from Equiv.ext zero_add, map_one]
  map_mul' g h := by
    rw [← map_mul]; congr 1; exact Equiv.ext fun x => by
      change Multiplicative.toAdd (g * h) + x =
        Multiplicative.toAdd g + (Multiplicative.toAdd h + x)
      rw [toAdd_mul, add_assoc]

/-- Four-spin color-difference site tensor in `ToricCodeGroup` coordinates. Source: SCP10. -/
def kitaevColorTensor (t r b l : G₂) (σ : KitaevBlockSpins) : ℂ :=
  kitaevBlockColorMatrix σ ![Multiplicative.toAdd t, Multiplicative.toAdd r,
    Multiplicative.toAdd b, Multiplicative.toAdd l]

/-- Three-spin reduced color-difference site tensor in `ToricCodeGroup` coordinates. -/
def kitaevReducedColorTensor (t r b l : G₂) (s : KitaevReducedSpins) : ℂ :=
  kitaevReducedColorMatrix s ![Multiplicative.toAdd t, Multiplicative.toAdd r,
    Multiplicative.toAdd b, Multiplicative.toAdd l]

/-- Split a four-spin block into its three active spins and fourth parity spin. Source: SCP10. -/
def kitaevBlockSplitEquiv : KitaevBlockSpins ≃ KitaevReducedSpins × KitaevBit where
  toFun σ := (![σ 0, σ 1, σ 2], σ 3)
  invFun p := ![p.1 0, p.1 1, p.1 2, p.2]
  left_inv _ := by funext i; fin_cases i <;> rfl
  right_inv _ := Prod.ext (by funext i; fin_cases i <;> rfl) rfl

/-- Four elements of the group of order two as four bits. -/
def kitaevColorTupleEquiv : (G₂ × G₂ × G₂ × G₂) ≃ (Fin 4 → KitaevBit) where
  toFun c := ![Multiplicative.toAdd c.1, Multiplicative.toAdd c.2.1,
    Multiplicative.toAdd c.2.2.1, Multiplicative.toAdd c.2.2.2]
  invFun p := (Multiplicative.ofAdd (p 0), Multiplicative.ofAdd (p 1),
    Multiplicative.ofAdd (p 2), Multiplicative.ofAdd (p 3))
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

/-- `kitaevColorSupportIsometry` reindexed to `ToricCodeGroup` virtual four-tuples. -/
def kitaevColorSupportIsometryGroup : Matrix (G₂ × G₂ × G₂ × G₂) KitaevReducedSpins ℂ :=
  Matrix.reindex kitaevColorTupleEquiv.symm (Equiv.refl _) kitaevColorSupportIsometry

/-- The reindexed color-support embedding is isometric. -/
theorem kitaevColorSupportIsometryGroup_isIsometry : kitaevColorSupportIsometryGroup.IsIsometry :=
  Matrix.IsIsometry.reindex kitaevColorSupportIsometry kitaevColorSupportIsometry_isIsometry _ _

private theorem kitaevReducedColorSpins_smul (z : G₂) (c : G₂ × G₂ × G₂ × G₂) :
    kitaevReducedColorSpins (kitaevColorTupleEquiv (z • c)) =
      kitaevReducedColorSpins (kitaevColorTupleEquiv c) := by
  rcases c with ⟨t, r, b, l⟩; funext i
  fin_cases i <;> simp [kitaevReducedColorSpins, kitaevColorTupleEquiv, toAdd_mul] <;>
    abel_nf <;> simp [show (2 : KitaevBit) = 0 by decide]

private theorem sum_star_reducedColorTensor_mul (η θ : G₂ × G₂ × G₂ × G₂) :
    (∑ s : KitaevReducedSpins, star (kitaevReducedColorTensor η.1 η.2.1 η.2.2.1 η.2.2.2 s) *
      kitaevReducedColorTensor θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 s) =
      ∑ z : G₂, if η = z • θ then (1 : ℂ) else 0 := by
  have heq : kitaevReducedColorSpins (kitaevColorTupleEquiv η) =
      kitaevReducedColorSpins (kitaevColorTupleEquiv θ) ↔ ∃ z : G₂, η = z • θ := by
    refine ⟨fun h => ⟨η.1 * θ.1⁻¹, kitaevColorTupleEquiv.injective
      (kitaevColorSupportEquiv.injective (Prod.ext ?_ (by
        simp [kitaevColorSupportEquiv, kitaevColorTupleEquiv, toAdd_mul])))⟩,
      fun ⟨z, hz⟩ => hz ▸ kitaevReducedColorSpins_smul z θ⟩
    change kitaevReducedColorSpins (kitaevColorTupleEquiv η) =
      kitaevReducedColorSpins (kitaevColorTupleEquiv ((η.1 * θ.1⁻¹) • θ))
    rw [kitaevReducedColorSpins_smul, h]
  rw [show (∑ s : KitaevReducedSpins, star (kitaevReducedColorTensor η.1 η.2.1 η.2.2.1 η.2.2.2 s) *
        kitaevReducedColorTensor θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 s) =
      if ∃ z : G₂, η = z • θ then (1 : ℂ) else 0 by
    simp only [← heq, kitaevReducedColorTensor, kitaevReducedColorMatrix, apply_ite star,
      star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]; rfl]
  by_cases hex : ∃ z : G₂, η = z • θ
  · obtain ⟨z₀, hz₀⟩ := hex
    rw [ite_eq_left_iff.mpr (fun h => (h ⟨z₀, hz₀⟩).elim), Finset.sum_eq_single z₀
      (fun z _ hne => ite_eq_right_iff.mpr fun h =>
        (hne (mul_right_cancel (congrArg Prod.fst (hz₀.symm.trans h))).symm).elim)
      (fun hm => (hm (Finset.mem_univ z₀)).elim)]
    simp [hz₀]
  · rw [ite_eq_right_iff.mpr (fun h => (hex h).elim)]
    exact (Finset.sum_eq_zero fun z _ => ite_eq_right_iff.mpr fun h => (hex ⟨z, h⟩).elim).symm

private theorem physicalMapSite_colorSupportIsometryGroup_reducedColorTensor :
    physicalMapSite kitaevColorSupportIsometryGroup kitaevReducedColorTensor =
      fun t r b l s => (↑(Real.sqrt 2) : ℂ) * averagingSite Ureg t r b l s := by
  funext t r b l η; let θ : G₂ × G₂ × G₂ × G₂ := (t, r, b, l)
  have hsum : physicalMapSite kitaevColorSupportIsometryGroup kitaevReducedColorTensor t r b l η =
      Complex.invSqrtTwo * ∑ z : G₂, if η = z • θ then (1 : ℂ) else 0 := by
    rw [← sum_star_reducedColorTensor_mul η θ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by
      change (Complex.invSqrtTwo * star (kitaevReducedColorMatrix s (kitaevColorTupleEquiv η))) *
        kitaevReducedColorTensor t r b l s = _; rw [mul_assoc]; rfl
  have havg : averagingSite Ureg t r b l η =
      (2 : ℂ)⁻¹ * ∑ z : G₂, if η = z • θ then (1 : ℂ) else 0 := by
    simpa [averagingSite, θ, ToricCodeGroup] using
      toMatrix_averageMap_torusLegRep_leftRegularMatrix (G := G₂) η θ
  rw [hsum, havg, ← mul_assoc, show Complex.invSqrtTwo = (↑(Real.sqrt 2) : ℂ) * (2 : ℂ)⁻¹ by
    rw [Complex.invSqrtTwo, Complex.invSqrt, eq_mul_inv_iff_mul_eq₀ (by norm_num : (2 : ℂ) ≠ 0),
      show (2 : ℂ) = (↑(Real.sqrt 2) : ℂ) * (↑(Real.sqrt 2) : ℂ) by
        rw [← pow_two, Complex.ofReal_sqrt_sq 2 zero_le_two, Complex.ofReal_ofNat],
      ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)),
      one_mul]]

/-- `kitaevReducedColorTensor` is `ToricCodeGroup`-isometric (factor `2`). Source: SCP10. -/
theorem isGIsometric_kitaevReducedColorTensor :
    IsGIsometric (torusLegRep Ureg) (siteMap kitaevReducedColorTensor) := by
  have hJ (z) (hz : z ∈ (torusLegRep Ureg).invariants) :
      kitaevColorSupportIsometryGroup *ᵥ siteMap kitaevReducedColorTensor z =
        (↑(Real.sqrt 2) : ℂ) • z := by
    have hcomp : Matrix.mulVecLin kitaevColorSupportIsometryGroup ∘ₗ
        siteMap kitaevReducedColorTensor =
        (↑(Real.sqrt 2) : ℂ) • (torusLegRep Ureg).averageMap := by
      rw [← siteMap_physicalMapSite, physicalMapSite_colorSupportIsometryGroup_reducedColorTensor,
        ← siteMap_averagingSite]
      exact LinearMap.ext fun _ => funext fun _ => by
        simp [siteMap_apply, Finset.mul_sum, mul_assoc]
    simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.smul_apply,
      Representation.averageMap_id _ z hz] using LinearMap.congr_fun hcomp z
  refine ⟨⟨fun g => LinearMap.ext fun x => funext fun s => ?_, fun x hx hTx => ?_⟩,
    ⟨2, two_pos, fun x hx y hy => ?_⟩⟩
  · simp only [LinearMap.comp_apply, siteMap_apply, torusLegRep_leftRegularMatrix_apply]
    refine (Finset.sum_congr rfl fun c _ => ?_).trans
      (Equiv.sum_comp (MulAction.toPermHom G₂ _ g⁻¹)
        fun c => kitaevReducedColorTensor c.1 c.2.1 c.2.2.1 c.2.2.2 s * x c)
    change kitaevReducedColorMatrix s (kitaevColorTupleEquiv c) * x (g⁻¹ • c) =
      kitaevReducedColorMatrix s (kitaevColorTupleEquiv (g⁻¹ • c)) * x (g⁻¹ • c)
    simp only [kitaevReducedColorMatrix, kitaevReducedColorSpins_smul]
  · have h := hJ x hx; rw [hTx, Matrix.mulVec_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos))
  · rw [← isIsometry_dotProduct kitaevColorSupportIsometryGroup_isIsometry, hJ x hx, hJ y hy,
      star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Complex.star_def, Complex.conj_ofReal, ← pow_two,
      Complex.ofReal_sqrt_sq 2 zero_le_two, Complex.ofReal_ofNat]

/-- Enumeration of the three retained physical bits by `Fin 8`. -/
def kitaevReducedSpinsEquivFin : KitaevReducedSpins ≃ Fin 8 :=
  Fintype.equivFinOfCardEq (by simp [KitaevReducedSpins, KitaevBit])

/-- Coarse three-spin reduced color-difference tensor with physical alphabet `Fin 8`. -/
def kitaevReducedColorFinTensor (t r b l : G₂) (k : Fin 8) : ℂ :=
  kitaevReducedColorTensor t r b l (kitaevReducedSpinsEquivFin.symm k)

/-- `kitaevReducedColorFinTensor` is `ToricCodeGroup`-isometric. Source: SCP10, §6.1, §7.1. -/
theorem isGIsometric_kitaevReducedColorFinTensor :
    IsGIsometric (torusLegRep Ureg) (siteMap kitaevReducedColorFinTensor) := by
  have ha := isGIsometric_kitaevReducedColorTensor
  refine ⟨⟨fun g => LinearMap.ext fun x => funext fun k =>
      congrFun (LinearMap.congr_fun (ha.invariant g) x) (kitaevReducedSpinsEquivFin.symm k),
    fun x hx hTx => ha.injOn_invariants x hx (funext fun s => by
      simpa only [siteMap_apply, kitaevReducedColorFinTensor, Equiv.symm_apply_apply,
        Pi.zero_apply] using congrFun hTx (kitaevReducedSpinsEquivFin s))⟩, ?_⟩
  obtain ⟨c, hc, hinner⟩ := ha.exists_inner_eq
  exact ⟨c, hc, fun x hx y hy => (kitaevReducedSpinsEquivFin.symm.sum_comp fun s =>
    star (siteMap kitaevReducedColorTensor x s) * siteMap kitaevReducedColorTensor y s).trans
    (hinner x hx y hy)⟩

/-- `kitaevReducedColorFinTensor` is `ToricCodeGroup`-injective. Source: SCP10, Def. 5.1. -/
theorem isGInjective_kitaevReducedColorFinTensor :
    IsGInjective (torusLegRep Ureg) (siteMap kitaevReducedColorFinTensor) :=
  isGIsometric_kitaevReducedColorFinTensor.toIsGInjective

end SiteLevel

/-! ### Global torus tiling, parity disentangling, norm scaling, and parent ground spaces -/

section TorusLevel

variable {width height : ℕ} [NeZero width] [NeZero height]
local notation "TV" => TorusVertex width height
local notation "FV" => TorusVertex (width * 2) (height * 2)
local notation "E_tile" => kitaevPeriodicTilingEquiv (width := width) (height := height)
local notation "E_blk" => kitaevPhysicalBlockingEquiv (width := width) (height := height)
local notation "B_mat" => kitaevPhysicalBlockingMatrix (width := width) (height := height)
local notation "PR" => torusLabelledPlaquetteRegion (width := width) (height := height)
local notation "RP8" => RegionPhysicalConfig (d := 8)
local notation "Ψ_red" =>
  torusGClosure (width := width) (height := height) Ureg kitaevReducedColorTensor
local notation "Ψ_finRed" =>
  torusGClosure (width := width) (height := height) Ureg kitaevReducedColorFinTensor
local notation "Ψ_avg" =>
  torusGClosure (width := width) (height := height) Ureg (averagingSite Ureg)

/-- The spin configurations with all ancillas in the state zero. -/
def zeroAncillaEmb : (TV → Fin 8) ↪ (TV → Fin 8) × (TV → KitaevBit) :=
  ⟨fun s => (s, 0), fun _ _ h => congrArg Prod.fst h⟩

private theorem doubleCoordinate_eq_zero_iff (n : ℕ) [NeZero n] (x : ZMod n) (b : Fin 2) :
    kitaevDoubleCoordinateEquiv n (x, b) = 0 ↔ x = 0 ∧ b = 0 := by
  have h0 : kitaevDoubleCoordinateEquiv n (0, 0) = 0 := by
    rw [kitaevDoubleCoordinateEquiv_apply]; simp
  rw [← h0, (kitaevDoubleCoordinateEquiv n).injective.eq_iff, Prod.ext_iff]

private theorem torusHorizontalClosureElement_tiling (h : G₂) (v : TV) (i : Fin 4) :
    torusHorizontalClosureElement (width := width * 2) (height := height * 2) h (E_tile (v, i)) =
      if i = 0 ∨ i = 1 then
        torusHorizontalClosureElement (width := width) (height := height) h v else 1 := by
  simp only [torusHorizontalClosureElement, show (E_tile (v, i)).1 + 1 =
    (E_tile (kitaevTiledRight (v, i))).1 from
      (congrArg Prod.fst (kitaevPeriodicTilingEquiv_right _)).symm]
  fin_cases i <;> simp [kitaevTiledRight, kitaevPeriodicTilingEquiv, kitaevCornerEquiv,
    doubleCoordinate_eq_zero_iff]

private theorem torusVerticalClosureElement_tiling (g : G₂) (v : TV) (i : Fin 4) :
    torusVerticalClosureElement (width := width * 2) (height := height * 2) g (E_tile (v, i)) =
      if i = 0 ∨ i = 3 then
        torusVerticalClosureElement (width := width) (height := height) g v else 1 := by
  simp only [torusVerticalClosureElement, show (E_tile (v, i)).2 + 1 =
    (E_tile (kitaevTiledUp (v, i))).2 from
      (congrArg Prod.snd (kitaevPeriodicTilingEquiv_up _)).symm]
  fin_cases i <;> simp [kitaevTiledUp, kitaevPeriodicTilingEquiv, kitaevCornerEquiv,
    doubleCoordinate_eq_zero_iff]

/-- Fine-torus checkerboard PEPS state on `2w × 2h` with twists `(g, h)`. Source: SCP10, §7.1. -/
def kitaevPeriodicFineTwistedState (g h : G₂) : (FV → KitaevBit) → ℂ := fun σ =>
  torusBondNetwork (kitaevPeriodicElementarySite (width := width) (height := height) σ)
    (torusHorizontalClosure kitaevBitShiftRep h) (torusVerticalClosure kitaevBitShiftRep g)

local notation "Ψ_fine" => kitaevPeriodicFineTwistedState (width := width) (height := height)

/-- At `(1, 1)`, `kitaevPeriodicFineTwistedState` is the untwisted fine-torus contraction. -/
theorem kitaevPeriodicFineTwistedState_one_one (σ : FV → KitaevBit) :
    Ψ_fine 1 1 σ = torusBondNetwork
      (kitaevPeriodicElementarySite (width := width) (height := height) σ) 1 1 := by
  unfold kitaevPeriodicFineTwistedState
  congr 1 <;> funext v <;> simp [torusHorizontalClosure, torusVerticalClosure]

/-- Twisted clockwise boundary pairs of coarse block `v` with seam twists `(g, h) ∈ ℤ₂²`. -/
def kitaevPeriodicTwistedBlockBoundary (g h : G₂)
    (hb vb : TV → KitaevBit × KitaevBit) (v : TV) : KitaevBlockBoundary :=
  let gv : KitaevBit := Multiplicative.toAdd (torusVerticalClosureElement g v)
  let hv : KitaevBit := Multiplicative.toAdd (torusHorizontalClosureElement h (v.1 - 1, v.2))
  ![(gv + (vb v).1, gv + (vb v).2), hb v, (vb (v.1, v.2 - 1)).swap,
    (hv + (hb (v.1 - 1, v.2)).2, hv + (hb (v.1 - 1, v.2)).1)]

/-- Contract all `2 × 2` checkerboard blocks with vertical twist `g` and horizontal twist `h`. -/
def kitaevPeriodicTwistedBlockedCoeff (g h : G₂) (σ : TV → KitaevBlockSpins) : ℂ :=
  ∑ hb : TV → KitaevBit × KitaevBit, ∑ vb : TV → KitaevBit × KitaevBit,
    ∏ v, kitaevCheckerboardBlock (kitaevPeriodicTwistedBlockBoundary g h hb vb v) (σ v)

private def twistedTiledBondEquiv :
    (((TV → KitaevBit × KitaevBit) × (TV → KitaevBit × KitaevBit)) ×
      (TV → Fin 4 → KitaevBit)) ≃
      ((TV × Fin 4 → KitaevBit) × (TV × Fin 4 → KitaevBit)) where
  toFun p := (fun q => ![(p.1.1 q.1).1, (p.1.1 q.1).2, p.2 q.1 2, p.2 q.1 0] q.2,
    fun q => ![(p.1.2 q.1).2, p.2 q.1 1, p.2 q.1 3, (p.1.2 q.1).1] q.2)
  invFun q := ((fun v => (q.1 (v, 0), q.1 (v, 1)), fun v => (q.2 (v, 3), q.2 (v, 0))),
    fun v => ![q.1 (v, 3), q.2 (v, 1), q.1 (v, 2), q.2 (v, 2)])
  left_inv _ := Prod.ext (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))
    (funext fun _ => funext fun i => by fin_cases i <;> rfl)
  right_inv _ := Prod.ext (funext fun ⟨_, i⟩ => by fin_cases i <;> rfl)
    (funext fun ⟨_, i⟩ => by fin_cases i <;> rfl)

/-- Global elimination of redundant paired-bond registers under arbitrary twists `(g, h)`.
Source: SCP10, Section 7.1, lines 2755–2827. -/
theorem kitaevPeriodicTwistedBlockedCoeff_eq_colorClosure (g h : G₂)
    (σ : TV → KitaevBlockSpins) :
    kitaevPeriodicTwistedBlockedCoeff g h σ =
      torusGClosure (width := width) (height := height) Ureg kitaevColorTensor g h σ := by
  rw [torusGClosure,
    torusBondNetwork_closure_perm Ureg (MulAction.toPermHom G₂ G₂) (fun _ => rfl),
    ← Fintype.sum_prod_type']
  let Ebit : ((TV → KitaevBit) × (TV → KitaevBit)) ≃ ((TV → G₂) × (TV → G₂)) :=
    (Equiv.piCongrRight fun _ : TV => Multiplicative.ofAdd).prodCongr
      (Equiv.piCongrRight fun _ : TV => Multiplicative.ofAdd)
  let dup : ((TV → KitaevBit) × (TV → KitaevBit)) →
      ((TV → KitaevBit × KitaevBit) × (TV → KitaevBit × KitaevBit)) :=
    fun p => (fun v => (p.1 v, p.1 v), fun v => (p.2 v, p.2 v))
  rw [← Ebit.sum_comp, kitaevPeriodicTwistedBlockedCoeff, ← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective dup (fun _ _ h =>
    Prod.ext (funext fun v => congrArg (fun z => (z.1 v).1) h)
      (funext fun v => congrArg (fun z => (z.2 v).1) h)) _ _ ?_ ?_).symm
  · intro p hp
    obtain ⟨v, hv⟩ : ∃ v, (p.1 v).2 ≠ (p.1 v).1 ∨ (p.2 v).2 ≠ (p.2 v).1 := by
      by_contra hne; push Not at hne
      exact hp ⟨(fun v => (p.1 v).1, fun v => (p.2 v).1), Prod.ext
        (funext fun v => Prod.ext rfl (hne v).1.symm)
        (funext fun v => Prod.ext rfl (hne v).2.symm)⟩
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [kitaevCheckerboardBlock_apply]; split_ifs with hc
    · exact hv.elim (fun hh => (hh (hc.1 1)).elim)
        (fun hvv => (hvv (add_left_cancel (hc.1 0))).elim)
    · rfl
  · intro p; refine Finset.prod_congr rfl fun v _ => ?_
    set gv := Multiplicative.toAdd (torusVerticalClosureElement g v)
    set hv := Multiplicative.toAdd (torusHorizontalClosureElement h (v.1 - 1, v.2))
    rw [kitaevCheckerboardBlock_apply,
      show kitaevPeriodicTwistedBlockBoundary g h (dup p).1 (dup p).2 v = fun i =>
        (![gv + p.2 v, p.1 v, p.2 (v.1, v.2 - 1), hv + p.1 (v.1 - 1, v.2)] i,
         ![gv + p.2 v, p.1 v, p.2 (v.1, v.2 - 1), hv + p.1 (v.1 - 1, v.2)] i) by
        funext i; fin_cases i <;> rfl]
    simp [kitaevColorTensor, kitaevBlockColorMatrix, torusPermutationSiteLabels,
      Ebit, gv, hv, toAdd_mul]

/-- Regrouping the fine-torus twisted contraction into `2 × 2` blocks (`w, h ≥ 1`). -/
theorem kitaevPeriodicFineTwistedState_eq_blocked (g h : G₂) (σ : FV → KitaevBit) :
    Ψ_fine g h σ = kitaevPeriodicTwistedBlockedCoeff g h (E_blk σ) := by
  let E := E_tile; let C := E.arrowCongr (Equiv.refl KitaevBit)
  rw [kitaevPeriodicFineTwistedState, torusBondNetwork_closure_perm kitaevBitShiftRep
      (fun a => Equiv.addLeft (Multiplicative.toAdd a)) (fun _ => rfl),
    ← Fintype.sum_prod_type', ← (C.prodCongr C).sum_comp, ← twistedTiledBondEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.prodCongr_apply]
  refine Finset.sum_congr₂ fun hb _ vb _ => ?_
  let blk (v : TV) (y : Fin 4 → KitaevBit) : ℂ :=
    let α := kitaevPeriodicTwistedBlockBoundary g h hb vb v
    kitaevElementaryTensor false ![(α 0).1, y 0, y 3, (α 3).2] (σ (E (v, 3))) *
    kitaevElementaryTensor true ![(α 0).2, (α 1).1, y 1, y 0] (σ (E (v, 0))) *
    kitaevElementaryTensor false ![y 1, (α 1).2, (α 2).1, y 2] (σ (E (v, 1))) *
    kitaevElementaryTensor true ![y 3, y 2, (α 2).2, (α 3).1] (σ (E (v, 2)))
  refine (Finset.sum_congr rfl fun x _ => ?_).trans ((Fintype.prod_sum blk).symm.trans rfl)
  let t := twistedTiledBondEquiv ((hb, vb), x)
  rw [← E.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v _ => ?_; rw [Fin.prod_univ_four]
  simp only [Prod.map_fst, Prod.map_snd]
  have hsite (i : Fin 4) :
      kitaevPeriodicElementarySite (width := width) (height := height) σ (E (v, i))
        (torusPermutationSiteLabels
          (fun q => Equiv.addLeft (Multiplicative.toAdd (torusHorizontalClosureElement h q)))
          (fun q => Equiv.addLeft (Multiplicative.toAdd (torusVerticalClosureElement g q)))
          (C t.1) (C t.2) (E (v, i))) =
      kitaevElementaryTensor (decide (i = 0 ∨ i = 2))
        ![Multiplicative.toAdd (torusVerticalClosureElement (width := width * 2)
            (height := height * 2) g (E (v, i))) + t.2 (v, i),
          t.1 (v, i), t.2 (kitaevTiledDown (v, i)),
          Multiplicative.toAdd (torusHorizontalClosureElement (width := width * 2)
            (height := height * 2) h (E (kitaevTiledLeft (v, i)))) +
            t.1 (kitaevTiledLeft (v, i))] (σ (E (v, i))) := by
    simp [kitaevPeriodicElementarySite, kitaevPeriodicTurned, torusPermutationSiteLabels,
      C, E, Equiv.arrowCongr_apply, ← kitaevPeriodicTilingEquiv_down,
      ← kitaevPeriodicTilingEquiv_left]
  rw [hsite 0, hsite 1, hsite 2, hsite 3]
  dsimp [blk, t, kitaevTiledDown, kitaevTiledLeft, twistedTiledBondEquiv,
    kitaevPeriodicTwistedBlockBoundary]
  simp only [E, torusHorizontalClosureElement_tiling, torusVerticalClosureElement_tiling,
    Fin.reduceEq, or_true, true_or, or_self, ite_true, ite_false, decide_true, decide_false,
    toAdd_one, zero_add]; ring

/-- **Twisted-sector global checkerboard blocking (`w, h ≥ 1`):** `Ψ_fine(g, h)` equals the
coarse color-difference closure under regrouping. Source: SCP10, §7.1. -/
theorem kitaevPeriodicFineTwistedState_eq_colorClosure (g h : G₂) (σ : FV → KitaevBit) :
    Ψ_fine g h σ =
      torusGClosure (width := width) (height := height) Ureg kitaevColorTensor g h (E_blk σ) := by
  rw [kitaevPeriodicFineTwistedState_eq_blocked, kitaevPeriodicTwistedBlockedCoeff_eq_colorClosure]

/-- **Twisted-sector dual quantum-double identification (`w, h ≥ 1`):** `Ψ_fine(g, h)` equals
the dual toric-code quantum-double torus closure. Source: SCP10, §7.1. -/
theorem kitaevPeriodicFineTwistedState_eq_quantumDoubleClosure (g h : G₂) (σ : FV → KitaevBit) :
    Ψ_fine g h σ =
      torusGClosure (width := width) (height := height) Ureg (quantumDoubleDualTensor G₂) g h
        (fun v => (Multiplicative.ofAdd (σ (E_tile (v, 3))),
          Multiplicative.ofAdd (σ (E_tile (v, 0))), Multiplicative.ofAdd (σ (E_tile (v, 1))),
          Multiplicative.ofAdd (σ (E_tile (v, 2))))) := by
  rw [kitaevPeriodicFineTwistedState_eq_colorClosure, torusGClosure, torusGClosure]
  refine Finset.sum_congr rfl fun β _ => congrArg _ (Finset.prod_congr rfl fun v _ => ?_)
  simpa [kitaevColorTensor, kitaevPhysicalBlockingEquiv] using
    kitaevBlockColorMatrix_eq_quantumDoubleDualTensor (fun i => σ (E_tile (v, i)))
      ![Multiplicative.toAdd (β v).2.2.2, Multiplicative.toAdd (β v).1,
        Multiplicative.toAdd (β (v.1, v.2 - 1)).2.2.1,
        Multiplicative.toAdd (β (v.1 - 1, v.2)).2.1]

/-- Vector form of twisted-sector global checkerboard blocking (`w, h ≥ 1`). Source: SCP10. -/
theorem kitaevPhysicalBlockingMatrix_mulVec_fineTwistedState (g h : G₂) :
    B_mat *ᵥ Ψ_fine g h =
      torusGClosure (width := width) (height := height) Ureg kitaevColorTensor g h := by
  funext τ; rw [kitaevPhysicalBlockingMatrix, Matrix.coordinateInclusion_equiv_mulVec,
    kitaevPeriodicFineTwistedState_eq_colorClosure, Equiv.apply_symm_apply]

/-- Depth-1 physical parity permutation applying `kitaevPhysicalParity` on each `2 × 2` block. -/
def kitaevGlobalPhysicalParity : Equiv.Perm (FV → KitaevBit) :=
  ((kitaevPhysicalBlockingEquiv (width := width) (height := height)).trans
    (Equiv.piCongrRight fun _ : TV => kitaevPhysicalParity)).trans
      (kitaevPhysicalBlockingEquiv (width := width) (height := height)).symm

/-- Ambient depth-1 physical parity unitary on `(FV → KitaevBit)`. Source: SCP10, §7.1. -/
def kitaevGlobalPhysicalParityMatrix : Matrix (FV → KitaevBit) (FV → KitaevBit) ℂ :=
  (kitaevGlobalPhysicalParity (width := width) (height := height)).permMatrix ℂ

local notation "U_par" => kitaevGlobalPhysicalParityMatrix (width := width) (height := height)

/-- `kitaevGlobalPhysicalParityMatrix` lies in `Matrix.unitaryGroup (FV → KitaevBit) ℂ`. -/
theorem kitaevGlobalPhysicalParityMatrix_mem_unitaryGroup :
    U_par ∈ Matrix.unitaryGroup (FV → KitaevBit) ℂ :=
  (kitaevGlobalPhysicalParity (width := width) (height := height)).permMatrix_mem_unitaryGroup

/-- `U_par` equals `⨂_{v ∈ TV} kitaevPhysicalParity` conjugated by `B_mat`. Source: SCP10. -/
theorem kitaevGlobalPhysicalParityMatrix_eq_conj_piKronecker :
    U_par = B_matᴴ *
      Matrix.piKronecker (fun _ : TV => kitaevPhysicalParity.permMatrix ℂ) * B_mat := by
  refine matrix_eq_of_mulVec fun ψ => funext fun σ => ?_
  rw [kitaevGlobalPhysicalParityMatrix, Matrix.permMatrix_mulVec, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kitaevPhysicalBlockingMatrix,
    Matrix.conjTranspose_coordinateInclusion_equiv, Matrix.coordinateInclusion_equiv_mulVec,
    Matrix.piKronecker_permMatrix_mulVec]
  dsimp only; rw [Matrix.coordinateInclusion_equiv_mulVec]; rfl

/-- Coordinate bijection splitting fine spins into per-block `(active, ancilla)` pairs. -/
def kitaevGlobalBlockSplitEquiv : (FV → KitaevBit) ≃ (TV → KitaevReducedSpins × KitaevBit) :=
  (kitaevPhysicalBlockingEquiv (width := width) (height := height)).trans
    (Equiv.piCongrRight fun _ : TV => kitaevBlockSplitEquiv)

/-- Depth-1 parity disentangler onto `TV → KitaevReducedSpins × KitaevBit`. Source: SCP10. -/
def kitaevGlobalBlockDisentangler :
    Matrix (TV → KitaevReducedSpins × KitaevBit) (FV → KitaevBit) ℂ :=
  Matrix.coordinateInclusion
    (kitaevGlobalBlockSplitEquiv (width := width) (height := height)).toEmbedding * U_par

local notation "U_blk" => kitaevGlobalBlockDisentangler (width := width) (height := height)

/-- `kitaevGlobalBlockDisentangler` is unitary between its coordinate spaces. -/
theorem kitaevGlobalBlockDisentangler_isUnitaryBetween : Matrix.IsUnitaryBetween U_blk :=
  (coordinateInclusion_equiv_isUnitaryBetween _).mul _ _
    ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr
      kitaevGlobalPhysicalParityMatrix_mem_unitaryGroup)

/-- The zero-ancilla state `|0⟩^{⊗ wh}` on the `w × h` parity-ancilla qubits. -/
def kitaevZeroAncillaState : (TV → KitaevBit) → ℂ := fun a => if a = 0 then 1 else 0

/-- **Global ancilla-disentangling identity (`w, h ≥ 1`):** for all `(g, h) ∈ ℤ₂²`,
`U_phys *ᵥ Ψ_fine(g, h) = Ψ_red(g, h) ⊗ |0⟩^{⊗ wh}`. Source: SCP10, §7.1. -/
theorem kitaevGlobalBlockDisentangler_mulVec_fineTwistedState (g h : G₂) :
    U_blk *ᵥ Ψ_fine g h = fun τ =>
      Ψ_red g h (fun v => (τ v).1) *
        kitaevZeroAncillaState (width := width) (height := height) (fun v => (τ v).2) := by
  have hstep : Matrix.piKronecker (fun _ : TV => kitaevPhysicalParity.permMatrix ℂ) *ᵥ
        torusGClosure (width := width) (height := height) Ureg kitaevColorTensor g h =
      Matrix.piKronecker (fun _ : TV => Matrix.coordinateInclusion kitaevPhysicalZeroEmbedding) *ᵥ
        Ψ_red g h := by
    change torusPhysicalMap _ _ = torusPhysicalMap _ _
    rw [torusPhysicalMap_torusGClosure, torusPhysicalMap_torusGClosure]
    congr 1; funext t r b l σ
    simpa only [Matrix.mul_apply, physicalMapSite, kitaevColorTensor, kitaevReducedColorTensor,
      kitaevColorTupleEquiv, Equiv.coe_fn_mk] using
      congrFun (congrFun kitaevPhysicalParity_mul_colorMatrix σ)
        (kitaevColorTupleEquiv (t, r, b, l))
  have hblock : U_blk *ᵥ Ψ_fine g h =
      Matrix.coordinateInclusion
          (Equiv.piCongrRight fun _ : TV => kitaevBlockSplitEquiv).toEmbedding *ᵥ
        (Matrix.piKronecker (fun _ : TV => kitaevPhysicalParity.permMatrix ℂ) *ᵥ
          torusGClosure (width := width) (height := height) Ureg kitaevColorTensor g h) := by
    rw [kitaevGlobalBlockDisentangler, kitaevGlobalPhysicalParityMatrix_eq_conj_piKronecker,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      kitaevPhysicalBlockingMatrix_mulVec_fineTwistedState, Matrix.mulVec_mulVec]
    congr 1; ext τ σ; rw [kitaevPhysicalBlockingMatrix,
      Matrix.conjTranspose_coordinateInclusion_equiv, Matrix.mul_coordinateInclusion]
    simp [Matrix.coordinateInclusion, kitaevGlobalBlockSplitEquiv]
  rw [hblock, hstep]; funext τ; rw [Matrix.coordinateInclusion_equiv_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply, Matrix.coordinateInclusion,
    Equiv.piCongrRight_symm_apply, Pi.map]
  have hiff (s : KitaevReducedSpins) (v : TV) :
      kitaevBlockSplitEquiv.symm (τ v) = kitaevPhysicalZeroEmbedding s ↔
        s = (τ v).1 ∧ (τ v).2 = 0 := by
    rw [show kitaevPhysicalZeroEmbedding s = kitaevBlockSplitEquiv.symm (s, 0) by
      funext i; fin_cases i <;> rfl, kitaevBlockSplitEquiv.symm.injective.eq_iff, Prod.ext_iff,
      eq_comm]
  rw [Finset.sum_eq_single (fun v => (τ v).1) (fun s _ hs => by
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hs
      rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
      exact ite_eq_right_iff.mpr fun h => (hv ((hiff (s v) v).mp h).1).elim)
    (fun hm => (hm (Finset.mem_univ _)).elim)]
  simp only [hiff, true_and, Finset.prod_boole, Finset.mem_univ, forall_true_left,
    kitaevZeroAncillaState, show (∀ v : TV, (τ v).2 = 0) ↔
      (fun v => (τ v).2) = (0 : TV → KitaevBit) from funext_iff.symm]; ring

/-- Global ancilla disentangling on arbitrary coherent superpositions (`w, h ≥ 1`). -/
theorem kitaevGlobalBlockDisentangler_mulVec_fineTwistedState_sum (c : G₂ × G₂ → ℂ) :
    U_blk *ᵥ (∑ p : G₂ × G₂, c p • Ψ_fine p.1 p.2) = fun τ =>
      (∑ p : G₂ × G₂, c p • Ψ_red p.1 p.2) (fun v => (τ v).1) *
        kitaevZeroAncillaState (width := width) (height := height) (fun v => (τ v).2) := by
  funext τ
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
    kitaevGlobalBlockDisentangler_mulVec_fineTwistedState, smul_eq_mul, Finset.sum_mul, mul_assoc]

/-- Composing `Ψ_red(g, h)` with `⨂_{v ∈ TV} kitaevColorSupportIsometryGroup` gives
`(√2)^{wh} Ψ_Π(g, h)` (`w, h ≥ 1`). Source: SCP10, Section 7.1. -/
theorem piKronecker_kitaevColorSupportIsometryGroup_mulVec_reducedColorClosure (g h : G₂) :
    Matrix.piKronecker (fun _ : TV => kitaevColorSupportIsometryGroup) *ᵥ Ψ_red g h =
      ((↑(Real.sqrt 2) : ℂ) ^ (width * height)) • Ψ_avg g h := by
  change torusPhysicalMap kitaevColorSupportIsometryGroup _ = _
  rw [torusPhysicalMap_torusGClosure, physicalMapSite_colorSupportIsometryGroup_reducedColorTensor]
  funext σ
  simp only [torusGClosure, torusBondNetwork, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [show Fintype.card TV = width * height by simp [TorusVertex, ZMod.card]]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dotProduct_fineTwistedState_eq_reduced (g h g' h' : G₂) :
    star (Ψ_fine g h) ⬝ᵥ Ψ_fine g' h' = star (Ψ_red g h) ⬝ᵥ Ψ_red g' h' := by
  rw [← isIsometry_dotProduct (kitaevGlobalBlockDisentangler_isUnitaryBetween (width := width)
      (height := height)).1, kitaevGlobalBlockDisentangler_mulVec_fineTwistedState,
    kitaevGlobalBlockDisentangler_mulVec_fineTwistedState]
  let eP := Equiv.arrowProdEquivProdArrow TV (fun _ => KitaevReducedSpins) (fun _ => KitaevBit)
  simp only [dotProduct, Pi.star_apply]; rw [← eP.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => (Finset.sum_eq_single (0 : TV → KitaevBit)
    (fun a _ ha => by simp [eP, kitaevZeroAncillaState, ha])
    (fun h0 => (h0 (Finset.mem_univ 0)).elim)).trans (by simp [eP, kitaevZeroAncillaState,
      Pi.zero_def])

/-- Exact inner-product scaling `⟨Ψ_fine, Ψ_fine'⟩ = 2^{wh} ⟨Ψ_Π, Ψ_Π'⟩`. Source: SCP10. -/
theorem kitaevPeriodicFineTwistedState_dotProduct_eq_averagingClosure (g h g' h' : G₂) :
    star (Ψ_fine g h) ⬝ᵥ Ψ_fine g' h' =
      (2 : ℂ) ^ (width * height) * (star (Ψ_avg g h) ⬝ᵥ Ψ_avg g' h') := by
  rw [dotProduct_fineTwistedState_eq_reduced, ← isIsometry_dotProduct
      (Matrix.IsIsometry.piKronecker (ν := TV) fun _ => kitaevColorSupportIsometryGroup_isIsometry),
    piKronecker_kitaevColorSupportIsometryGroup_mulVec_reducedColorClosure,
    piKronecker_kitaevColorSupportIsometryGroup_mulVec_reducedColorClosure,
    star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1; rw [star_pow, Complex.star_def, Complex.conj_ofReal, ← mul_pow, ← pow_two,
    Complex.ofReal_sqrt_sq 2 zero_le_two, Complex.ofReal_ofNat]

/-- Closed-form overlap `⟨Ψ_fine(g, h), Ψ_fine(g', h')⟩ = 2^{2wh+1} δ_{(g,h),(g',h')}`. -/
theorem kitaevPeriodicFineTwistedState_dotProduct (g h g' h' : G₂) :
    star (Ψ_fine g h) ⬝ᵥ Ψ_fine g' h' =
      if g = g' ∧ h = h' then (2 : ℂ) ^ (2 * (width * height) + 1) else 0 := by
  have hcard : (Fintype.card G₂ : ℂ) = 2 := by simp [ToricCodeGroup]
  rw [dotProduct_fineTwistedState_eq_reduced]; simp only [dotProduct, Pi.star_apply]
  rw [sum_star_torusGClosure_regular_mul kitaevReducedColorTensor (2 : ℂ)
      (fun η θ => by rw [hcard, div_self (by norm_num), one_mul]
                     exact sum_star_reducedColorTensor_mul η θ) g h g' h',
    show Fintype.card TV = width * height by simp [TorusVertex, ZMod.card], hcard,
    show (∑ x : G₂, if h * x = x * h' ∧ g * x = x * g' then (1 : ℂ) else 0) =
      if g = g' ∧ h = h' then 2 else 0 by
      have hiff (x : G₂) : (h * x = x * h' ∧ g * x = x * g') ↔ (g = g' ∧ h = h') := by
        rw [mul_comm x h', mul_comm x g']; simp [and_comm]
      simp only [hiff, Finset.sum_const, Finset.card_univ]; split_ifs <;> simp [ToricCodeGroup]]
  split_ifs <;> [rw [two_mul, pow_succ, pow_add]; rw [mul_zero]]

/-- Exact Euclidean norm scaling `‖Ψ_fine(g, h)‖ = 2^{wh/2} ‖Ψ_Π(g, h)‖`. Source: SCP10. -/
theorem norm_kitaevPeriodicFineTwistedState_eq_rpow_mul_averagingClosure (g h : G₂) :
    ‖WithLp.toLp 2 (Ψ_fine g h)‖ =
      (2 : ℝ) ^ (((width * height : ℕ) : ℝ) / 2) * ‖WithLp.toLp 2 (Ψ_avg g h)‖ := by
  set α : ℝ := (2 : ℝ) ^ (((width * height : ℕ) : ℝ) / 2)
  have hsq : ‖WithLp.toLp 2 (Ψ_fine g h)‖ ^ 2 = (α * ‖WithLp.toLp 2 (Ψ_avg g h)‖) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast α, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast,
      norm_sq_toLp_eq_re_dotProduct, norm_sq_toLp_eq_re_dotProduct,
      kitaevPeriodicFineTwistedState_dotProduct_eq_averagingClosure,
      show (2 : ℂ) ^ (width * height) = (((2 : ℝ) ^ (width * height) : ℝ) : ℂ) by norm_cast,
      Complex.re_ofReal_mul]
  nlinarith [norm_nonneg (WithLp.toLp 2 (Ψ_fine g h)),
    show 0 ≤ α * ‖WithLp.toLp 2 (Ψ_avg g h)‖ from
      mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _)]

/-- Pairwise orthogonality of the four fine twisted sectors (`w, h ≥ 1`). Source: SCP10, §7.1. -/
theorem kitaevPeriodicFineTwistedState_orthogonal {g h g' h' : G₂} (hne : (g, h) ≠ (g', h')) :
    star (Ψ_fine g h) ⬝ᵥ Ψ_fine g' h' = 0 := by
  rw [kitaevPeriodicFineTwistedState_dotProduct]
  exact ite_eq_right_iff.mpr fun ⟨hg, hh⟩ => (hne (Prod.ext hg hh)).elim

/-- Four-dimensional linear independence of `{Ψ_fine(g, h)}` (`w, h ≥ 1`). Source: SCP10. -/
theorem linearIndependent_kitaevPeriodicFineTwistedState :
    LinearIndependent ℂ (fun p : G₂ × G₂ => Ψ_fine p.1 p.2) := by
  set c : ℂ := (2 : ℂ) ^ (2 * (width * height) + 1)
  refine LinearIndependent.of_pairwise_dual_eq_zero_one (fun p : G₂ × G₂ => Ψ_fine p.1 p.2)
    (fun p => c⁻¹ • dotProductBilin ℂ ℂ (star (Ψ_fine p.1 p.2))) (fun p q hpq => by
      change c⁻¹ * (star (Ψ_fine p.1 p.2) ⬝ᵥ Ψ_fine q.1 q.2) = 0
      rw [kitaevPeriodicFineTwistedState_orthogonal hpq, mul_zero]) (fun p => by
      change c⁻¹ * (star (Ψ_fine p.1 p.2) ⬝ᵥ Ψ_fine p.1 p.2) = 1
      rw [kitaevPeriodicFineTwistedState_dotProduct,
        ite_eq_left_iff.mpr (fun h => (h ⟨rfl, rfl⟩).elim),
        inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))])

/-- The four-dimensional fine twisted-sector span on the `2w × 2h` torus (`w, h ≥ 1`). -/
def kitaevFineTwistedSectorSpan : Submodule ℂ ((FV → KitaevBit) → ℂ) :=
  Submodule.span ℂ (Set.range fun p : G₂ × G₂ => Ψ_fine p.1 p.2)

local notation "S_fine" => kitaevFineTwistedSectorSpan (width := width) (height := height)

/-- `kitaevFineTwistedSectorSpan` has complex dimension four (`w, h ≥ 1`). Source: SCP10. -/
theorem finrank_kitaevFineTwistedSectorSpan : Module.finrank ℂ S_fine = 4 := by
  rw [kitaevFineTwistedSectorSpan, finrank_span_eq_card
    (linearIndependent_kitaevPeriodicFineTwistedState (width := width) (height := height))]
  simp [ToricCodeGroup]

/-- Coordinate bijection `(FV → KitaevBit) ≃ (TV → Fin 8) × (TV → KitaevBit)`. -/
def kitaevGlobalAncillaSplitFinEquiv : (FV → KitaevBit) ≃ (TV → Fin 8) × (TV → KitaevBit) :=
  ((kitaevGlobalBlockSplitEquiv (width := width) (height := height)).trans
    (Equiv.arrowProdEquivProdArrow TV (fun _ => KitaevReducedSpins) (fun _ => KitaevBit))).trans
    ((Equiv.piCongrRight fun _ : TV => kitaevReducedSpinsEquivFin).prodCongr (Equiv.refl _))

/-- Depth-1 parity disentangler `(FV → KitaevBit) → (TV → Fin 8) × (TV → KitaevBit)`. -/
def kitaevGlobalDisentanglerFin : Matrix ((TV → Fin 8) × (TV → KitaevBit)) (FV → KitaevBit) ℂ :=
  Matrix.coordinateInclusion
    (kitaevGlobalAncillaSplitFinEquiv (width := width) (height := height)).toEmbedding * U_par

local notation "U_fin" => kitaevGlobalDisentanglerFin (width := width) (height := height)

/-- `kitaevGlobalDisentanglerFin` is unitary between its coordinate spaces. -/
theorem kitaevGlobalDisentanglerFin_isUnitaryBetween : Matrix.IsUnitaryBetween U_fin :=
  (coordinateInclusion_equiv_isUnitaryBetween _).mul _ _
    ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr
      kitaevGlobalPhysicalParityMatrix_mem_unitaryGroup)

/-- Isometric inclusion `φ ↦ φ ⊗ |0⟩^{⊗ wh}` on `(TV → Fin 8) × (TV → KitaevBit)`. -/
def kitaevZeroAncillaInclusion : Matrix ((TV → Fin 8) × (TV → KitaevBit)) (TV → Fin 8) ℂ :=
  Matrix.coordinateInclusion (zeroAncillaEmb (width := width) (height := height))

local notation "I₀" => kitaevZeroAncillaInclusion (width := width) (height := height)

/-- `kitaevZeroAncillaInclusion` is an isometry. -/
theorem kitaevZeroAncillaInclusion_isIsometry : Matrix.IsIsometry I₀ :=
  Matrix.coordinateInclusion_isometry _

/-- Global ancilla-disentangling identity in `Fin 8` coordinates (`w, h ≥ 1`). Source: SCP10. -/
theorem kitaevGlobalDisentanglerFin_mulVec_fineTwistedState (g h : G₂) :
    U_fin *ᵥ Ψ_fine g h = I₀ *ᵥ Ψ_finRed g h := by
  let eOut : (TV → KitaevReducedSpins × KitaevBit) ≃ (TV → Fin 8) × (TV → KitaevBit) :=
    (Equiv.arrowProdEquivProdArrow TV (fun _ => KitaevReducedSpins) (fun _ => KitaevBit)).trans
      ((Equiv.piCongrRight fun _ : TV => kitaevReducedSpinsEquivFin).prodCongr (Equiv.refl _))
  have hcomp : U_fin = Matrix.coordinateInclusion eOut.toEmbedding * U_blk := by
    rw [kitaevGlobalDisentanglerFin, kitaevGlobalBlockDisentangler, ← Matrix.mul_assoc]
    congr 1; ext p σ; rw [Matrix.mul_coordinateInclusion]
    simp [Matrix.coordinateInclusion, kitaevGlobalAncillaSplitFinEquiv, eOut]
  have hz (s : TV → Fin 8) : zeroAncillaEmb (width := width) (height := height) s = (s, 0) := rfl
  rw [hcomp, ← Matrix.mulVec_mulVec, kitaevGlobalBlockDisentangler_mulVec_fineTwistedState]
  funext ⟨k, a⟩; rw [Matrix.coordinateInclusion_equiv_mulVec]
  simp only [Matrix.mulVec, dotProduct, kitaevZeroAncillaInclusion, Matrix.coordinateInclusion,
    hz, Prod.mk.injEq, kitaevZeroAncillaState]
  by_cases ha : a = 0
  · simp [ha, eOut, Pi.zero_def, eq_comm]; rfl
  · simp [ha, eOut]

/-- Orthogonal projector onto `kitaevFineTwistedSectorSpan`. Source: SCP10, §7.1 & Thm 5.7. -/
def kitaevFineTwistedSectorProjector : Matrix (FV → KitaevBit) (FV → KitaevBit) ℂ :=
  ((2 : ℂ) ^ (2 * (width * height) + 1))⁻¹ •
    ∑ p : G₂ × G₂, Matrix.vecMulVec (Ψ_fine p.1 p.2) (star (Ψ_fine p.1 p.2))

/-- Orthogonal projector onto the coarse reduced ground space on `TV → Fin 8`. -/
def kitaevCoarseReducedGroundProjector : Matrix (TV → Fin 8) (TV → Fin 8) ℂ :=
  ((2 : ℂ) ^ (2 * (width * height) + 1))⁻¹ •
    ∑ p : G₂ × G₂, Matrix.vecMulVec (Ψ_finRed p.1 p.2) (star (Ψ_finRed p.1 p.2))

/-- Rank-one orthogonal projector `|0⟩⟨0|^{⊗ wh}` onto the zero-ancilla register. -/
def kitaevZeroAncillaProjector : Matrix (TV → KitaevBit) (TV → KitaevBit) ℂ :=
  Matrix.single (0 : TV → KitaevBit) 0 (1 : ℂ)

local notation "P_fine" => kitaevFineTwistedSectorProjector (width := width) (height := height)
local notation "P_coarse" =>
  kitaevCoarseReducedGroundProjector (width := width) (height := height)
local notation "P₀" => kitaevZeroAncillaProjector (width := width) (height := height)

private theorem orthogonalProjector_eq_of_range_eq {ι : Type*} [Fintype ι]
    {P Q : Matrix ι ι ℂ} (hPH : P.IsHermitian) (hPI : P * P = P)
    (hQH : Q.IsHermitian) (hQI : Q * Q = Q)
    (hrange : (Matrix.mulVecLin P).range = (Matrix.mulVecLin Q).range) : P = Q := by
  have hmul : ∀ {A B : Matrix ι ι ℂ}, B * B = B →
      (Matrix.mulVecLin A).range ≤ (Matrix.mulVecLin B).range → B * A = A :=
    fun hBI hle => matrix_eq_of_mulVec fun x => by
      obtain ⟨y, hy⟩ := hle ⟨x, rfl⟩; simp only [Matrix.mulVecLin_apply] at hy
      rw [← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, hBI]
  calc P = (Q * P)ᴴ := by rw [hmul hQI hrange.le, hPH.eq]
    _ = P * Q := by rw [Matrix.conjTranspose_mul, hPH.eq, hQH.eq]
    _ = Q := hmul hPI hrange.ge

private theorem sum_vecMulVec_projector_props {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (v : α → ι → ℂ) (c : ℝ) (hc : 0 < c)
    (hdot : ∀ a b, star (v a) ⬝ᵥ v b = if a = b then (c : ℂ) else 0) :
    let P : Matrix ι ι ℂ := (c : ℂ)⁻¹ • ∑ a, Matrix.vecMulVec (v a) (star (v a))
    P.IsHermitian ∧ P * P = P ∧
      (Matrix.mulVecLin P).range = Submodule.span ℂ (Set.range v) := by
  intro P; have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hmv (x : ι → ℂ) : P *ᵥ x = ∑ a : α, ((c : ℂ)⁻¹ * (star (v a) ⬝ᵥ x)) • v a := by
    simp only [P, Matrix.smul_mulVec, Matrix.sum_mulVec, Finset.smul_sum]; funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hfix (a : α) : P *ᵥ v a = v a := by
    rw [hmv, Finset.sum_eq_single a
      (fun b _ hne => by rw [hdot b a, ite_eq_right_iff.mpr (fun h => (hne h).elim)]; simp)
      (fun hm => (hm (Finset.mem_univ a)).elim),
      hdot a a, ite_eq_left_iff.mpr (fun h => (h rfl).elim), inv_mul_cancel₀ hc0, one_smul]
  refine ⟨by
      change Pᴴ = P; ext i j
      simp only [P, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_mul', star_sum, star_inv₀,
        star_star]
      rw [Complex.star_def, Complex.conj_ofReal]; exact congrArg _ (Finset.sum_congr rfl fun _ _ =>
        mul_comm _ _),
    matrix_eq_of_mulVec fun x => by
      rw [← Matrix.mulVec_mulVec, hmv x, Matrix.mulVec_sum]; simp_rw [Matrix.mulVec_smul, hfix],
    le_antisymm (fun _ ⟨x, hx⟩ => by
        rw [← hx, Matrix.mulVecLin_apply, hmv]
        exact Submodule.sum_mem _ fun a _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
      (Submodule.span_le.mpr fun _ ⟨a, ha⟩ => ha ▸ ⟨v a, hfix a⟩)⟩

private theorem mul_vecMulVec_conjTranspose {m n : Type*} [Fintype n]
    (A : Matrix m n ℂ) (v : n → ℂ) :
    A * Matrix.vecMulVec v (star v) * Aᴴ = Matrix.vecMulVec (A *ᵥ v) (star (A *ᵥ v)) := by
  ext x y; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `P_fine` is Hermitian, idempotent, and has range `S_fine` (`w, h ≥ 1`). Source: SCP10. -/
theorem kitaevFineTwistedSectorProjector_props :
    Matrix.IsHermitian P_fine ∧ P_fine * P_fine = P_fine ∧
      (Matrix.mulVecLin P_fine).range = S_fine := by
  simpa only [kitaevFineTwistedSectorProjector, kitaevFineTwistedSectorSpan,
    Complex.ofReal_pow, Complex.ofReal_ofNat] using
    sum_vecMulVec_projector_props (fun p : G₂ × G₂ => Ψ_fine p.1 p.2)
      ((2 : ℝ) ^ (2 * (width * height) + 1)) (by positivity) (fun p q => by
        rw [kitaevPeriodicFineTwistedState_dotProduct]; simp only [Prod.ext_iff]
        split_ifs <;> norm_cast)

/-- **Exact orthogonal projector conjugation (`w, h ≥ 1`):** `U_fin` conjugates `P_fine` to
`P_coarse ⊗ₖ |0⟩⟨0|^{⊗ wh}`. Source: SCP10, Section 7.1. -/
theorem kitaevGlobalDisentanglerFin_conj_fineTwistedSectorProjector :
    U_fin * P_fine * U_finᴴ = P_coarse ⊗ₖ P₀ := by
  have hz (s : TV → Fin 8) : zeroAncillaEmb (width := width) (height := height) s = (s, 0) := rfl
  have hI (M : Matrix (TV → Fin 8) (TV → Fin 8) ℂ) : I₀ * M * I₀ᴴ = M ⊗ₖ P₀ := by
    ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, kitaevZeroAncillaInclusion, kitaevZeroAncillaProjector,
      Matrix.coordinateInclusion, Matrix.single_apply, hz, Prod.mk.injEq]
    by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0 <;> simp [h1, h2, eq_comm]
  rw [← hI]; simp only [kitaevFineTwistedSectorProjector, kitaevCoarseReducedGroundProjector,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_vecMulVec_conjTranspose, mul_vecMulVec_conjTranspose,
    kitaevGlobalDisentanglerFin_mulVec_fineTwistedState]

private theorem parentKernel_eq_span_reducedColorFin [Fact (1 < width)] [Fact (1 < height)]
    (P : (q : TV) → Matrix (RP8 (PR q)) (RP8 (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent kitaevReducedColorFinTensor q (P q)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin 8)
      torusLabelledPlaquetteRegion P).hamiltonian).ker =
      Submodule.span ℂ (Set.range fun p : G₂ × G₂ => Ψ_finRed p.1 p.2) := by
  rw [IsGInjective.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan
      isGInjective_kitaevReducedColorFinTensor (width := width) (height := height) P hP]
  congr 1; ext x
  exact ⟨fun ⟨⟨p, _⟩, hx⟩ => ⟨p, hx⟩, fun ⟨p, hx⟩ => ⟨⟨p, Commute.all _ _⟩, hx⟩⟩

/-- **Parent ground-space isometric conjugation (`w, h ≥ 2`):** `U_fin` maps `S_fine` onto
`(ker H_coarse) ⊗ ℂ |0⟩^{⊗ wh}`. Source: SCP10, Theorems 5.7, 5.9, and Section 7.1. -/
theorem map_kitaevGlobalDisentanglerFin_fineTwistedSectorSpan_eq_parentKernel_tensor_zero
    [Fact (1 < width)] [Fact (1 < height)]
    (P : (q : TV) → Matrix (RP8 (PR q)) (RP8 (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent kitaevReducedColorFinTensor q (P q)) :
    Submodule.map (Matrix.mulVecLin U_fin) S_fine =
      Submodule.map (Matrix.mulVecLin I₀)
        (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin 8)
          torusLabelledPlaquetteRegion P).hamiltonian).ker := by
  rw [parentKernel_eq_span_reducedColorFin P hP, kitaevFineTwistedSectorSpan,
    Submodule.map_span, Submodule.map_span]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Matrix.mulVecLin_apply,
    kitaevGlobalDisentanglerFin_mulVec_fineTwistedState]

/-- `P_coarse` is the orthogonal projector onto `ker H_coarse` (`w, h ≥ 2`). Source: SCP10. -/
theorem kitaevCoarseReducedGroundProjector_props_of_parentKernel
    [Fact (1 < width)] [Fact (1 < height)]
    (P : (q : TV) → Matrix (RP8 (PR q)) (RP8 (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent kitaevReducedColorFinTensor q (P q)) :
    Matrix.IsHermitian P_coarse ∧ P_coarse * P_coarse = P_coarse ∧
      (Matrix.mulVecLin P_coarse).range =
        (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin 8)
          torusLabelledPlaquetteRegion P).hamiltonian).ker := by
  rw [parentKernel_eq_span_reducedColorFin P hP]
  simpa only [kitaevCoarseReducedGroundProjector, Complex.ofReal_pow, Complex.ofReal_ofNat] using
    sum_vecMulVec_projector_props (fun p : G₂ × G₂ => Ψ_finRed p.1 p.2)
      ((2 : ℝ) ^ (2 * (width * height) + 1)) (by positivity) (fun p q => by
        rw [← isIsometry_dotProduct (kitaevZeroAncillaInclusion_isIsometry
            (width := width) (height := height)),
          ← kitaevGlobalDisentanglerFin_mulVec_fineTwistedState,
          ← kitaevGlobalDisentanglerFin_mulVec_fineTwistedState,
          isIsometry_dotProduct (kitaevGlobalDisentanglerFin_isUnitaryBetween
            (width := width) (height := height)).1, kitaevPeriodicFineTwistedState_dotProduct]
        simp only [Prod.ext_iff]; split_ifs <;> norm_cast)

/-- **Unconditional ground-space projector conjugation (`w, h ≥ 2`):** `U_fin` conjugates
`Q_fine` to `Q_coarse ⊗ₖ |0⟩⟨0|^{⊗ wh}`, and `U_par` conjugates it to its reindexing.
Source: SCP10, Theorems 5.7, 5.9, and Section 7.1. -/
theorem kitaevGlobalDisentanglerFin_conj_groundProjector_of_parentKernel
    [Fact (1 < width)] [Fact (1 < height)]
    (P : (q : TV) → Matrix (RP8 (PR q)) (RP8 (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent kitaevReducedColorFinTensor q (P q))
    (Q_fine : Matrix (FV → KitaevBit) (FV → KitaevBit) ℂ) (hQfH : Q_fine.IsHermitian)
    (hQfI : Q_fine * Q_fine = Q_fine) (hQfR : (Matrix.mulVecLin Q_fine).range = S_fine)
    (Q_coarse : Matrix (TV → Fin 8) (TV → Fin 8) ℂ) (hQcH : Q_coarse.IsHermitian)
    (hQcI : Q_coarse * Q_coarse = Q_coarse)
    (hQcR : (Matrix.mulVecLin Q_coarse).range = (Matrix.mulVecLin (ManyBody.Interaction.ofPlace
      (X := fun _ ↦ Fin 8) torusLabelledPlaquetteRegion P).hamiltonian).ker) :
    U_fin * Q_fine * U_finᴴ = Q_coarse ⊗ₖ P₀ ∧
    U_par * Q_fine * U_parᴴ = Matrix.reindex
      (kitaevGlobalAncillaSplitFinEquiv (width := width) (height := height)).symm
      (kitaevGlobalAncillaSplitFinEquiv (width := width) (height := height)).symm
      (Q_coarse ⊗ₖ P₀) := by
  obtain ⟨hPfH, hPfI, hPfR⟩ :=
    kitaevFineTwistedSectorProjector_props (width := width) (height := height)
  obtain ⟨hPcH, hPcI, hPcR⟩ := kitaevCoarseReducedGroundProjector_props_of_parentKernel P hP
  have hconj : U_fin * Q_fine * U_finᴴ = Q_coarse ⊗ₖ P₀ := by
    rw [orthogonalProjector_eq_of_range_eq hQfH hQfI hPfH hPfI (hQfR.trans hPfR.symm),
      orthogonalProjector_eq_of_range_eq hQcH hQcI hPcH hPcI (hQcR.trans hPcR.symm)]
    exact kitaevGlobalDisentanglerFin_conj_fineTwistedSectorProjector
  refine ⟨hconj, ?_⟩
  let e := kitaevGlobalAncillaSplitFinEquiv (width := width) (height := height)
  rw [show U_par * Q_fine * U_parᴴ = (Matrix.coordinateInclusion e.toEmbedding)ᴴ *
      (U_fin * Q_fine * U_finᴴ) * Matrix.coordinateInclusion e.toEmbedding by
    simp only [kitaevGlobalDisentanglerFin, e, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.coordinateInclusion e.toEmbedding)ᴴ,
      Matrix.coordinateInclusion_isometry e.toEmbedding, Matrix.one_mul, Matrix.mul_one],
    hconj, Matrix.coordinateInclusion_compression]
  ext σ τ; simp [Matrix.reindex_apply, e]

/-- Canonical plaquette projector Hamiltonian corollary (`w, h ≥ 2`). Source: SCP10. -/
theorem map_kitaevGlobalDisentanglerFin_fineTwistedSectorSpan_eq_projectorParentKernel_tensor_zero
    [Fact (1 < width)] [Fact (1 < height)] :
    Submodule.map (Matrix.mulVecLin U_fin) S_fine =
      Submodule.map (Matrix.mulVecLin I₀) (Matrix.mulVecLin (ManyBody.Interaction.ofPlace
        (X := fun _ ↦ Fin 8) torusLabelledPlaquetteRegion (torusLabelledPlaquetteProjector
          (width := width) (height := height) kitaevReducedColorFinTensor)).hamiltonian).ker :=
  map_kitaevGlobalDisentanglerFin_fineTwistedSectorSpan_eq_parentKernel_tensor_zero
    (torusLabelledPlaquetteProjector kitaevReducedColorFinTensor)
    (isTorusLabelledPlaquetteParent_projector kitaevReducedColorFinTensor)

end TorusLevel

end TNLean.PEPS
