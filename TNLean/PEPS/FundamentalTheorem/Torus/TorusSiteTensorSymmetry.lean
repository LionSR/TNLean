/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TNLean.PEPS.FundamentalTheorem.Torus.TorusSiteTensorFundamentalTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import QICLean.Algebra.Kronecker.PiKroneckerRange
import TNLean.PEPS.FundamentalTheorem.ConnectedGraph.NormalPhysicalSymmetry

/-!
# On-site symmetries of normal PEPS on all tori

The PEPS of a normal site tensor is invariant under `U(g) ⊗ ⋯ ⊗ U(g)` on every torus, up to a
scalar, if and only if `U(g)` acts on the site tensor as a character times a gauge by two
projective representations, one for the horizontal and one for the vertical bonds.

* `physicalSiteTensor`: a matrix acting on the physical leg of a site tensor.
* `IsNormalSiteTensor.symmetric_iff_exists_projective`: the characterization.

## References

* arXiv:2011.12127, lines 1437–1443 and 1964
* arXiv:1804.04964, `Papers/1804.04964/paper_normal.tex`, lines 1696–1713
-/

@[expose] public section

open scoped Matrix

namespace TNLean.PEPS

variable {width height d D L K : ℕ} [NeZero width] [NeZero height]

/-- A physical matrix acting on a site tensor. -/
def physicalSiteTensor (U : Matrix (Fin d) (Fin d) ℂ)
    (a : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ :=
  fun t r u l s ↦ ∑ s', U s s' * a t r u l s'

/-- Gauges compose. -/
theorem gaugeSiteTensor_mul (X Y X' Y' : GL (Fin D) ℂ)
    (b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) :
    gaugeSiteTensor X Y (gaugeSiteTensor X' Y' b) = gaugeSiteTensor (X * X') (Y * Y') b := by
  funext t r u l s
  have hprod : ∀ ζ : Fin 4 → Fin D,
      ∑ ξ : Fin 4 → Fin D, (Y.val t (ξ 0) * Y'.val (ξ 0) (ζ 0)) *
        ((X'⁻¹).val (ζ 1) (ξ 1) * (X⁻¹).val (ξ 1) r) *
        ((Y'⁻¹).val (ζ 2) (ξ 2) * (Y⁻¹).val (ξ 2) u) * (X.val l (ξ 3) * X'.val (ξ 3) (ζ 3)) =
      (Y * Y').val t (ζ 0) * (X * X')⁻¹.val (ζ 1) r * (Y * Y')⁻¹.val (ζ 2) u *
        (X * X').val l (ζ 3) := fun ζ ↦ by
    have h := Finset.prod_univ_sum (fun _ : Fin 4 ↦ (Finset.univ : Finset (Fin D)))
      ![fun j ↦ Y.val t j * Y'.val j (ζ 0), fun j ↦ (X'⁻¹).val (ζ 1) j * (X⁻¹).val j r,
        fun j ↦ (Y'⁻¹).val (ζ 2) j * (Y⁻¹).val j u, fun j ↦ X.val l j * X'.val j (ζ 3)]
    rw [Fintype.piFinset_univ] at h
    simp only [Fin.prod_univ_four] at h
    rw [mul_inv_rev, mul_inv_rev]
    simp only [Units.val_mul, Matrix.mul_apply]
    exact h.symm
  simp only [gaugeSiteTensor, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [← hprod, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ξ _ ↦ by ring

/-- Actions on the physical and on the virtual legs commute. -/
theorem physicalSiteTensor_gaugeSiteTensor (U : Matrix (Fin d) (Fin d) ℂ) (X Y : GL (Fin D) ℂ)
    (b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) :
    physicalSiteTensor U (gaugeSiteTensor X Y b) =
      gaugeSiteTensor X Y (physicalSiteTensor U b) := by
  funext t r u l s
  simp only [physicalSiteTensor, gaugeSiteTensor, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Physical matrices compose. -/
theorem physicalSiteTensor_mul (U V : Matrix (Fin d) (Fin d) ℂ)
    (a : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) :
    physicalSiteTensor (U * V) a = physicalSiteTensor U (physicalSiteTensor V a) := by
  funext t r u l s
  simp only [physicalSiteTensor, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Acting with `U` on every site of the PEPS is acting with `U` on the site tensor. -/
theorem piKronecker_mulVec_torusSiteState (U : Matrix (Fin d) (Fin d) ℂ)
    (a : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) :
    Matrix.piKronecker (fun _ : TorusVertex width height ↦ U) *ᵥ torusSiteState a =
      torusSiteState (physicalSiteTensor U a) := by
  funext σ
  rw [Matrix.piKronecker_mulVec_apply]
  simp only [torusSiteState, torusBondNetwork, physicalSiteTensor, Fintype.prod_sum,
    Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem gaugeSiteTensor_smul (X Y : GL (Fin D) ℂ) (c : ℂ)
    (b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) :
    gaugeSiteTensor X Y (c • b) = c • gaugeSiteTensor X Y b := by
  funext t r u l s
  simp only [gaugeSiteTensor, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem physicalSiteTensor_smul (U : Matrix (Fin d) (Fin d) ℂ) (c : ℂ)
    (b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) :
    physicalSiteTensor U (c • b) = c • physicalSiteTensor U b := by
  funext t r u l s
  simp only [physicalSiteTensor, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem physicalSiteTensor_one (b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) :
    physicalSiteTensor 1 b = b := by
  funext t r u l s
  simp [physicalSiteTensor, Matrix.one_apply]

/-- A site tensor whose state on one torus is a nonzero multiple of that of a normal site
tensor is related to it by a gauge and a scalar. -/
private theorem exists_gaugeSiteTensor_of_stateCoeff_eq_mul
    [Fact (2 < width)] [Fact (2 < height)]
    {a b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ}
    (hb : IsNormalTorusArcWindowPEPS L K (torusSiteTensor (width := width) (height := height) b))
    (hL : 0 < L) (hK : 0 < K) (hw : 2 * L + 1 ≤ width) (hh : 2 * K + 1 ≤ height) {θ : ℂ}
    (hθ : θ ≠ 0) (hab : ∀ σ : TorusVertex width height → Fin d,
      torusSiteState a σ = θ * torusSiteState b σ) :
    ∃ (X Y : GL (Fin D) ℂ) (lam : ℂ), lam ^ (width * height) = θ ∧
      ∀ t r u l s, a t r u l s = lam * gaugeSiteTensor X Y b t r u l s := by
  have hn : 0 < width * height := Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq θ hn
  have hc0 : c ≠ 0 := by rintro rfl; exact hθ (by rw [← hc, zero_pow hn.ne'])
  let a' : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ := fun t r u l s ↦ c⁻¹ * a t r u l s
  have hstate : SameState (torusSiteTensor (width := width) (height := height) b)
      (torusSiteTensor a') := fun σ ↦ by
    rw [← torusSiteState_eq_stateCoeff, ← torusSiteState_eq_stateCoeff,
      torusSiteState_const_mul (a := a') (b := a) (fun _ _ _ _ _ ↦ rfl), hab, inv_pow, hc,
      inv_mul_cancel_left₀ hθ]
  have ha' : IsNormalTorusArcWindowPEPS L K
      (torusSiteTensor (width := width) (height := height) a') :=
    { arcWindow_injective := fun s ↦ regionBlockedTensorInjective_of_sameState_of_bondDim_eq _ _ _
        (hb.arcWindow_injective s)
        (hb.windowComplement_injective (regionInjectivityUnionClosure_of_overlap _ hb.bondDim_pos)
          hL hK (by omega) (by omega) s) hb.bondDim_pos rfl hstate
      bondDim_pos := hb.bondDim_pos }
  obtain ⟨_hD, X, Y, lam, hlam, h⟩ :=
    exists_gaugeSiteTensor_of_sameState ha' hb hL hK hw hh hstate.symm
  refine ⟨X, Y, c * lam, by rw [mul_pow, hc, hlam, mul_one], fun t r u l s ↦ ?_⟩
  rw [mul_assoc]
  exact (inv_mul_eq_iff_eq_mul₀ hc0).1 (h t r u l s)

private theorem projMk_eq_of_val_eq_smul {X X' : GL (Fin D) ℂ} {c : ℂˣ}
    (h : X'.val = (c : ℂ) • X.val) :
    Matrix.ProjGenLinGroup.mk X' = Matrix.ProjGenLinGroup.mk X := by
  have hX : X' = Matrix.GeneralLinearGroup.scalar (Fin D) c * X := Units.ext <| by
    simpa only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      ← Matrix.smul_eq_diagonal_mul] using h
  rw [hX, map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul]

/-- **On-site symmetries of a normal PEPS.** Let `U` be a representation of a group on the physical
space of a normal site tensor `a`. The PEPS of `a` is invariant up to a scalar under
`U(g) ⊗ ⋯ ⊗ U(g)` on every torus if and only if
`U(g) a = φ(g) a (X(g) ⊗ Y(g) ⊗ X(g)⁻¹ ⊗ Y(g)⁻¹)` with matrices `X(g)` and `Y(g)` independent
of the size. Here `φ` is a character, and `X` and `Y` are projective representations.
Source: arXiv:2011.12127, lines 1437–1443 and 1964. -/
theorem IsNormalSiteTensor.symmetric_iff_exists_projective {G : Type*} [Group G]
    {a : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ} (ha : IsNormalSiteTensor a)
    (U : G →* Matrix (Fin d) (Fin d) ℂ) :
    (∀ (g : G) (w h : ℕ) [NeZero w] [NeZero h], ∃ θ : ℂ,
      Matrix.piKronecker (fun _ : TorusVertex w h ↦ U g) *ᵥ torusSiteState a =
        θ • torusSiteState a) ↔
    ∃ (φ : G →* ℂˣ) (X Y : G → GL (Fin D) ℂ) (P Q : G →* Matrix.ProjGenLinGroup (Fin D) ℂ),
      (∀ g, P g = Matrix.ProjGenLinGroup.mk (X g) ∧ Q g = Matrix.ProjGenLinGroup.mk (Y g)) ∧
      ∀ g, physicalSiteTensor (U g) a = (φ g : ℂ) • gaugeSiteTensor (X g)⁻¹ (Y g)⁻¹ a := by
  refine ⟨fun hsym ↦ ?_, ?_⟩
  swap
  · rintro ⟨φ, X, Y, -, -, -, h⟩ g w h' _ _
    refine ⟨(φ g : ℂ) ^ (w * h'), ?_⟩
    rw [piKronecker_mulVec_torusSiteState]
    funext σ
    rw [torusSiteState_const_mul (b := gaugeSiteTensor (X g)⁻¹ (Y g)⁻¹ a) (lam := φ g)
      (fun t r u l s ↦ by rw [h g]; rfl), torusSiteState_gaugeSiteTensor]
    rfl
  have key : ∀ g, ∃ (X Y : GL (Fin D) ℂ) (φ : ℂˣ),
      physicalSiteTensor (U g) a = (φ : ℂ) • gaugeSiteTensor X Y a := fun g ↦ by
    obtain ⟨L, K, hL, hK, ha⟩ := ha
    have h2 : ∀ m : ℕ, Fact (2 < 2 * m + 3) := fun m ↦ ⟨by omega⟩
    obtain ⟨θ, hθ⟩ := hsym g (2 * L + 3) (2 * K + 3)
    have hN := ha (2 * L + 3) (2 * K + 3) (by omega) (by omega)
    have hθ0 : θ ≠ 0 := by
      rintro rfl
      obtain ⟨σ, hσ⟩ := hN.exists_stateCoeff_ne_zero hL hK (by omega) (by omega)
      have h1 := piKronecker_mulVec_torusSiteState (width := 2 * L + 3) (height := 2 * K + 3)
        (U g⁻¹) (physicalSiteTensor (U g) a)
      rw [← piKronecker_mulVec_torusSiteState (U g), hθ, zero_smul, Matrix.mulVec_zero,
        ← physicalSiteTensor_mul, ← map_mul, inv_mul_cancel, map_one,
        physicalSiteTensor_one] at h1
      exact hσ ((torusSiteState_eq_stateCoeff a σ).symm.trans (congrFun h1 σ).symm)
    obtain ⟨X, Y, lam, hlam, h⟩ := exists_gaugeSiteTensor_of_stateCoeff_eq_mul hN hL hK
      (by omega) (by omega) hθ0 fun σ ↦ by
        rw [← piKronecker_mulVec_torusSiteState, hθ]
        rfl
    have hlam0 : lam ≠ 0 := by
      rintro rfl
      exact hθ0 (by rw [← hlam, zero_pow (by positivity)])
    exact ⟨X, Y, Units.mk0 lam hlam0, by funext t r u l s; exact h t r u l s⟩
  choose X Y φ hφ using key
  have hmul : ∀ g h, φ (g * h) = φ g * φ h ∧ ∃ cx cy : ℂˣ,
      (X (g * h)).val = (cx : ℂ) • (X h * X g).val ∧
        (Y (g * h)).val = (cy : ℂ) • (Y h * Y g).val := fun g h ↦ by
    have h1 : (φ (g * h) : ℂ) • gaugeSiteTensor (X (g * h)) (Y (g * h)) a =
        ((φ g * φ h : ℂˣ) : ℂ) • gaugeSiteTensor (X h * X g) (Y h * Y g) a := by
      rw [← hφ, map_mul, physicalSiteTensor_mul, hφ h, physicalSiteTensor_smul,
        physicalSiteTensor_gaugeSiteTensor, hφ g, gaugeSiteTensor_smul, gaugeSiteTensor_mul,
        smul_smul, Units.val_mul, mul_comm]
    have h2 : gaugeSiteTensor (X (g * h)) (Y (g * h)) a =
        (((φ (g * h))⁻¹ * (φ g * φ h) : ℂˣ) : ℂ) • gaugeSiteTensor (X h * X g) (Y h * Y g) a := by
      rw [Units.val_mul, mul_smul, ← h1, smul_smul, Units.inv_mul, one_smul]
    obtain ⟨hlam, hprop⟩ := ha.gaugeSiteTensor_unique (X := X h * X g) (Y := Y h * Y g)
      (X' := X (g * h)) (Y' := Y (g * h)) (lam := (((φ (g * h))⁻¹ * (φ g * φ h) : ℂˣ) : ℂ))
      fun t r u l s ↦ by rw [h2]; rfl
    exact ⟨inv_mul_eq_one.1 (Units.ext hlam), hprop⟩
  refine ⟨MonoidHom.mk' φ fun g h ↦ (hmul g h).1, fun g ↦ (X g)⁻¹, fun g ↦ (Y g)⁻¹,
    MonoidHom.mk' (fun g ↦ Matrix.ProjGenLinGroup.mk (X g)⁻¹) fun g h ↦ ?_,
    MonoidHom.mk' (fun g ↦ Matrix.ProjGenLinGroup.mk (Y g)⁻¹) fun g h ↦ ?_,
    fun g ↦ ⟨rfl, rfl⟩, fun g ↦ ?_⟩
  · obtain ⟨-, cx, -, hx, -⟩ := hmul g h
    rw [map_inv, projMk_eq_of_val_eq_smul hx, ← map_inv, mul_inv_rev, map_mul]
  · obtain ⟨-, -, cy, -, hy⟩ := hmul g h
    rw [map_inv, projMk_eq_of_val_eq_smul hy, ← map_inv, mul_inv_rev, map_mul]
  · rw [inv_inv, inv_inv]
    exact hφ g

end TNLean.PEPS
