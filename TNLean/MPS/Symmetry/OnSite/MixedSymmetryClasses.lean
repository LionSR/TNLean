/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.NormalBlocks.BalancedGauge
public import TNLean.MPS.Symmetry.OnSite.MixedSymmetry
public import QICLean.Algebra.Cohomology.ConjugateProjectiveRepresentation
import QICLean.Algebra.Unitary.IsometricFrameEmbedding
import TNLean.MPS.FundamentalTheorem.InjectivePhase
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# The cohomology classes of a state with time-reversal and reflection symmetry

Let a normal tensor generate states that are invariant under a group `G` of on-site unitaries
combined with time reversal and reflection. In the balanced gauge the symmetry `g` acts on the
tensor by a phase `φ g` and a unitary gauge `X g`. The phases form a one-cocycle and the gauges a
projective representation, whose factor system is a two-cocycle; time reversal conjugates the
coefficients of the first, and the product of time reversal and reflection those of the second. The
two classes depend only on the state.

* `MPSTensor.IsMixedSymmetricState.exists_isBalanced_cocycles`: the cocycles of an invariant state.
* `MPSTensor.parityUnitaryClass_eq_of_mpv_eq_smul`: their classes are invariants of the state.

**Local fix (gauge for reflections):** the source takes the gauges to be unitary for every tensor in
canonical form. With `∑ (A i)ᴴ * A i = 1` this holds for on-site symmetries and time reversal but
not for reflection, because the transposed tensor satisfies the other normalization. The balanced
gauge `MPSTensor.IsBalanced` treats both sides alike, and every normal tensor has one. Documented
in `docs/paper-gaps/rmp_reflection_unitary_gauge.tex`.

Source: arXiv:2011.12127, Section III.A, `Papers/2011.12127/TN-Review-main.tex`, lines 1114–1130.
-/

public section

open Matrix MPTensor SymmetryParity ConjugateProjectiveRepresentation groupCohomology
open scoped ComplexOrder

namespace MPSTensor

variable {d D : ℕ}

/-- A unitary combination of the matrices does not change the Kraus map. -/
private theorem mapLM_unitary_sum {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (L : Fin d → Matrix (Fin D) (Fin D) ℂ) :
    Kraus.mapLM (fun i => ∑ j, U i j • L j) = Kraus.mapLM L := by
  ext1 Z
  change ∑ i, (∑ j, U i j • L j) * Z * (∑ j, U i j • L j)ᴴ = ∑ j, L j * Z * (L j)ᴴ
  have h (j k : Fin d) : ∑ i, U i j * star (U i k) = if j = k then 1 else 0 := by
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) k) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simpa only [Matrix.star_apply, mul_comm, eq_comm] using h1
  calc _ = ∑ i, ∑ j, ∑ k, (U i j * star (U i k)) • (L j * Z * (L k)ᴴ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [conjTranspose_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ∑ j, ∑ k, (∑ i, U i j * star (U i k)) • (L j * Z * (L k)ᴴ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
    _ = _ := by
        simp only [h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem isBalanced_of_sums {K : MPSTensor d D} {σ : Matrix (Fin D) (Fin D) ℂ}
    (hp : σ.PosDef) (h1 : ∑ i, K i * σ * (K i)ᴴ = σ) (h2 : ∑ i, (K i)ᴴ * σ * K i = σ) :
    IsBalanced K σ :=
  ⟨hp, h1, by
    change ∑ i, (K i)ᴴ * σ * ((K i)ᴴ)ᴴ = σ
    simpa only [conjTranspose_conjTranspose]⟩

/-- Time reversal and reflection preserve balanced tensors. -/
private theorem isBalanced_symmetryLetter {A : MPSTensor d D} {σ : Matrix (Fin D) (Fin D) ℂ}
    (h : IsBalanced A σ) (t r : SymmetryParity) :
    IsBalanced (fun i => symmetryLetter t r (A i)) (parityConjMatrix (t * r) σ) := by
  obtain ⟨hp, hR, hL⟩ := h
  have hstar : σ.map star = σᵀ := by
    conv_rhs => rw [← hp.isHermitian.eq]
    rfl
  have hR' : ∑ i, A i * σ * (A i)ᴴ = σ := hR
  have hL' : ∑ i, (A i)ᴴ * σ * A i = σ := by
    refine Eq.trans ?_ hL
    exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_conjTranspose]
  have hms (M : Matrix (Fin D) (Fin D) ℂ) : (M.map star)ᴴ = Mᵀ := by ext i j; simp
  have hts (M : Matrix (Fin D) (Fin D) ℂ) : (Mᵀ)ᴴ = M.map star := by ext i j; simp
  have hct (M : Matrix (Fin D) (Fin D) ℂ) : (Mᴴ)ᵀ = M.map star := by ext i j; simp
  have hRT : ∑ i, (A i).map star * σᵀ * (A i)ᵀ = σᵀ := by
    conv_rhs => rw [← hR', transpose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transpose_mul, transpose_mul, hct, Matrix.mul_assoc]
  have hLT : ∑ i, (A i)ᵀ * σᵀ * (A i).map star = σᵀ := by
    conv_rhs => rw [← hL', transpose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transpose_mul, transpose_mul, hct, Matrix.mul_assoc]
  rcases symmetryParity_cases t with rfl | rfl <;> rcases symmetryParity_cases r with rfl | rfl
  · simpa using IsBalanced.mk hp hR hL
  · simp only [symmetryLetter_reflection, _root_.one_mul, parityConjMatrix_odd, hstar]
    exact isBalanced_of_sums hp.transpose (by simpa only [hts] using hLT)
      (by simpa only [hts] using hRT)
  · simp only [symmetryLetter_timeReversal, _root_.mul_one, parityConjMatrix_odd, hstar]
    exact isBalanced_of_sums hp.transpose (by simpa only [hms] using hRT)
      (by simpa only [hms] using hLT)
  · simp only [symmetryLetter_both, oddParity_mul_self, parityConjMatrix_one]
    exact isBalanced_of_sums hp (by simpa only [conjTranspose_conjTranspose] using hL')
      (by simpa only [conjTranspose_conjTranspose] using hR')

/-- A unitary action on the physical space, with time reversal and reflection, preserves balanced
tensors. -/
theorem IsBalanced.mixedTensorAction {A : MPSTensor d D} {σ : Matrix (Fin D) (Fin D) ℂ}
    (h : IsBalanced A σ) {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (t r : SymmetryParity) :
    IsBalanced (mixedTensorAction A U t r) (parityConjMatrix (t * r) σ) := by
  have h1 := isBalanced_symmetryLetter h t r
  refine ⟨h1.posDef, ?_, ?_⟩
  · rw [show MPSTensor.mixedTensorAction A U t r =
      fun i => ∑ j, U i j • SymmetryParity.symmetryLetter t r (A j) from rfl,
      mapLM_unitary_sum hU, h1.right_fixed]
  · have h2 : (fun i => (MPSTensor.mixedTensorAction A U t r i)ᴴ) =
        fun i => ∑ j, U.map star i j • (SymmetryParity.symmetryLetter t r (A j))ᴴ := by
      ext1 i
      simp [MPSTensor.mixedTensorAction, conjTranspose_sum, conjTranspose_smul]
    rw [h2, mapLM_unitary_sum (Matrix.map_star_mem_unitaryGroup_iff.mpr hU), h1.left_fixed]

private theorem parityConjMatrix_mem_unitaryGroup {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X ∈ Matrix.unitaryGroup (Fin D) ℂ) (p : SymmetryParity) :
    parityConjMatrix p X ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  rcases symmetryParity_cases p with rfl | rfl
  · simpa using hX
  · simpa using Matrix.map_star_mem_unitaryGroup_iff.mpr hX

/-- Uniqueness of a phase and a unitary gauge of a normal tensor. -/
private theorem unitary_gauge_unique [NeZero D] {A : MPSTensor d D} (hA : Kraus.IsNormal A)
    {X Y : Matrix (Fin D) (Fin D) ℂ} (hX : X ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hY : Y ∈ Matrix.unitaryGroup (Fin D) ℂ) {a b : ℂ} (ha : a ≠ 0)
    (h : ∀ i, a • (Xᴴ * A i * X) = b • (Yᴴ * A i * Y)) :
    a = b ∧ ∃ u : Units ℂ, X = (u : ℂ) • Y := by
  let x : GL (Fin D) ℂ := Unitary.toUnits ⟨X, hX⟩
  let y : GL (Fin D) ℂ := Unitary.toUnits ⟨Y, hY⟩
  have hx := Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup x hX
  have hy := Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup y hY
  obtain ⟨h1, u, hu⟩ := gauge_phase_unique_of_isNormal hA (X := x) (Y := y) (c := a⁻¹ * b)
    fun i => by
      rw [hx, hy]
      change Xᴴ * A i * X = (a⁻¹ * b) • (Yᴴ * A i * Y)
      rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ ha, one_smul]
  exact ⟨eq_of_inv_mul_eq_one h1, u, hu⟩

section Classes

variable {G : Type} [Group G] (t r : G →* SymmetryParity) (U : G → Matrix (Fin d) (Fin d) ℂ)

/-- **Invariance of the periodic states.** Every periodic vector of `A` is mapped to a multiple of
itself by the unitary `U g`, combined with complex conjugation if `t g` is odd and with reversal of
the sites if `r g` is odd. Source: arXiv:2011.12127, lines 1114–1120. -/
def IsMixedSymmetricState (A : MPSTensor d D) : Prop :=
  ∀ g N, 0 < N → ∃ c : ℂ, ∀ s : Fin N → Fin d,
    mpv (mixedTensorAction A (U g) (t g) (r g)) s = c * mpv A s

variable {t r U}

/-- For an invariant state of a normal tensor, every symmetry acts by a nonzero factor and an
invertible gauge. Source: arXiv:2011.12127, lines 1116–1120. -/
theorem IsMixedSymmetricState.exists_gauge [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) (hU : ∀ g, U g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hmul : ∀ g h, U (g * h) = U g * parityConjMatrix (t g) (U h))
    (hsym : IsMixedSymmetricState t r U A) (g : G) :
    ∃ (c : ℂˣ) (X : GL (Fin D) ℂ), ∀ i,
      mixedTensorAction A (U g) (t g) (r g) i = (c : ℂ) • (X⁻¹.val * A i * X.val) := by
  have hU1 : U 1 = 1 := by
    have h1 := hmul 1 1
    rw [mul_one, map_one, parityConjMatrix_one] at h1
    have h2 := Matrix.mem_unitaryGroup_iff'.mp (hU 1)
    calc U 1 = star (U 1) * (U 1 * U 1) := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
      _ = 1 := by rw [← h1, h2]
  have hne : ∃ N, 0 < N ∧ ∃ s : Fin N → Fin d,
      mpv (mixedTensorAction A (U g) (t g) (r g)) s ≠ 0 := by
    obtain ⟨L, hL, hinj⟩ := id hA
    refine ⟨L + 1, L.succ_pos, not_forall_not.1 fun h0 ↦ ?_⟩
    refine mpv_ne_zero_of_isNBlkInjective hinj hL le_rfl (funext fun s ↦ ?_)
    have h1 : A = mixedTensorAction (mixedTensorAction A (U g) (t g) (r g)) (U g⁻¹) (t g⁻¹)
        (r g⁻¹) := by
      rw [mixedTensorAction_comp, ← hmul, inv_mul_cancel, ← _root_.map_mul, inv_mul_cancel,
        ← _root_.map_mul, inv_mul_cancel, map_one, map_one, hU1]
      ext1 i
      simp [mixedTensorAction, Matrix.one_apply]
    rw [h1, mpv_mixedTensorAction]
    exact Finset.sum_eq_zero fun τ _ ↦ by rw [not_not.1 (h0 _), map_zero, mul_zero]
  obtain ⟨c, hc, X, hX⟩ := exists_gaugeEquiv_smul_of_mpv_eq_smul_of_isNormal hA (hsym g) hne
  exact ⟨Units.mk0 c hc, X⁻¹, fun i => by
    rw [hX, inv_inv, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Units.val_mk0]⟩

/-- For an invariant state of a balanced tensor, every symmetry acts by a phase and a unitary
gauge. Source: arXiv:2011.12127, lines 1116–1120. -/
theorem IsMixedSymmetricState.exists_unitary_gauge [NeZero D] {A : MPSTensor d D}
    {σ : Matrix (Fin D) (Fin D) ℂ} (hA : Kraus.IsNormal A) (hσ : IsBalanced A σ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hmul : ∀ g h, U (g * h) = U g * parityConjMatrix (t g) (U h))
    (hsym : IsMixedSymmetricState t r U A) (g : G) :
    ∃ φ : unitary ℂ, ∃ X ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ i,
      mixedTensorAction A (U g) (t g) (r g) i = (φ : ℂ) • (Xᴴ * A i * X) := by
  obtain ⟨c, X, hX⟩ := hsym.exists_gauge hA hU hmul g
  obtain ⟨hcc, W, hW, h⟩ := hσ.exists_unitary_gauge hA (hσ.mixedTensorAction (hU g) (t g) (r g)) hX
  exact ⟨⟨c, Unitary.mem_iff.mpr ⟨hcc, by rw [mul_comm]; exact hcc⟩⟩, W, hW, h⟩

/-- **The cocycles of an invariant state.** Let the balanced normal tensor `A` generate states that
are invariant under a group of unitary on-site symmetries, time reversal and reflection. Then
`S_g(A)^i = φ g • (X g)ᴴ * A i * X g`, where `φ` is a one-cocycle for the action of time reversal by
conjugation, and the unitary matrices `X g` form a projective representation whose factor system is
a two-cocycle for conjugation by the product of the two parities.
Source: arXiv:2011.12127, lines 1119–1129. -/
theorem IsMixedSymmetricState.exists_cocycles [NeZero D] {A : MPSTensor d D}
    {σ : Matrix (Fin D) (Fin D) ℂ} (hA : Kraus.IsNormal A) (hσ : IsBalanced A σ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hmul : ∀ g h, U (g * h) = U g * parityConjMatrix (t g) (U h))
    (hsym : IsMixedSymmetricState t r U A) :
    ∃ (φ : G → unitary ℂ) (ω : G × G → unitary ℂ)
      (ρ : ConjugateProjectiveRepresentation (t * r) (fun p => Unitary.toUnits (ω p)) (D := D)),
      IsMixedSymmetric A t r U (fun g => (φ g : ℂ))
        (fun g => (ρ.X g : Matrix (Fin D) (Fin D) ℂ)) ∧
      (letI := parityUnitaryAction t; IsMulCocycle₁ φ) ∧
      (letI := parityUnitaryAction (t * r); IsMulCocycle₂ ω) := by
  choose φ X hX hφ using hsym.exists_unitary_gauge hA hσ hU hmul
  have hφ0 (g) : (φ g : ℂ) ≠ 0 := (Unitary.toUnits (φ g)).ne_zero
  have hcomp (g h : G) : (φ (g * h) : ℂ) = parityConj (t g) (φ h) * φ g ∧
      ∃ u : Units ℂ, X (g * h) = (u : ℂ) • (X g * parityConjMatrix ((t * r) g) (X h)) := by
    refine unitary_gauge_unique hA (hX _)
      (mul_mem (hX g) (parityConjMatrix_mem_unitaryGroup (hX h) _)) (hφ0 _) fun i => ?_
    rw [← hφ, hmul, _root_.map_mul, _root_.map_mul, ← mixedTensorAction_comp, funext (hφ h),
      mixedTensorAction_conjugation, hφ, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  choose u hu using fun g h => (hcomp g h).2
  let ω₀ : ScalarCocycle G := fun p => (u p.1 p.2)⁻¹
  let ρ₀ : ConjugateProjectiveRepresentation (t * r) ω₀ (D := D) :=
    { X := fun g => Unitary.toUnits ⟨X g, hX g⟩
      unitary := hX
      map_mul' := fun g h => by
        change X g * parityConjMatrix ((t * r) g) (X h) = ((u g h)⁻¹ : Units ℂ).val • X (g * h)
        rw [hu, smul_smul, Units.inv_mul, one_smul] }
  let ω : G × G → unitary ℂ := fun p => unitaryScalar (ω₀ p) (ρ₀.factor_unitary hD p.1 p.2)
  let ρ : ConjugateProjectiveRepresentation (t * r) (fun p => Unitary.toUnits (ω p)) (D := D) :=
    { X := ρ₀.X
      unitary := ρ₀.unitary
      map_mul' := ρ₀.map_mul' }
  refine ⟨φ, ω, ρ, hφ, fun g h => Subtype.ext ?_, fun g h k => ?_⟩
  · refine (hcomp g h).1.trans ?_
    rw [← parityUnitary_coe]
    rfl
  · apply Unitary.toUnits_injective
    have h1 := ρ.isMulCocycle₂ hD g h k
    change Unitary.toUnits (ω (g * h, k) * ω (g, h)) =
      Unitary.toUnits (parityUnitary ((t * r) g) (ω (h, k)) * ω (g, h * k))
    rw [_root_.map_mul, _root_.map_mul, parityUnitary_toUnits]
    exact h1

/-- Invariance is a property of the periodic vectors up to nonzero factors. -/
theorem IsMixedSymmetricState.of_mpv_eq_smul {D' : ℕ} {A : MPSTensor d D} {B : MPSTensor d D'}
    (hsym : IsMixedSymmetricState t r U A)
    (hAB : ∀ N, 0 < N → ∃ c : ℂ, c ≠ 0 ∧ ∀ s : Fin N → Fin d, mpv B s = c * mpv A s) :
    IsMixedSymmetricState t r U B := by
  intro g N hN
  obtain ⟨c, hc, hB⟩ := hAB N hN
  obtain ⟨e, he⟩ := hsym g N hN
  refine ⟨parityConj (t g) c * e * c⁻¹, fun s => ?_⟩
  have h : mpv (mixedTensorAction B (U g) (t g) (r g)) s =
      parityConj (t g) c * mpv (mixedTensorAction A (U g) (t g) (r g)) s := by
    rw [mpv_mixedTensorAction, mpv_mixedTensorAction, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hB, _root_.map_mul]
    ring
  rw [h, he, hB]
  field_simp

/-- **The cocycles of a normal tensor with an invariant state.** Every normal tensor whose states
are invariant under a group of unitary on-site symmetries, time reversal and reflection has a
nonzero multiple that is gauge equivalent to a balanced normal tensor `B`, on which the symmetries
act by phases and unitary gauges as in `IsMixedSymmetricState.exists_cocycles`. By
`parityUnitaryClass_eq_of_mpv_eq_smul` the two classes do not depend on `B` or on the choices.
Source: arXiv:2011.12127, lines 1114–1130. -/
theorem IsMixedSymmetricState.exists_isBalanced_cocycles [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) (hU : ∀ g, U g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hmul : ∀ g h, U (g * h) = U g * parityConjMatrix (t g) (U h))
    (hsym : IsMixedSymmetricState t r U A) :
    ∃ (B : MPSTensor d D) (ζ : ℂ) (σ : Matrix (Fin D) (Fin D) ℂ),
      ζ ≠ 0 ∧ GaugeEquiv (ζ • A) B ∧ Kraus.IsNormal B ∧ IsBalanced B σ ∧
      ∃ (φ : G → unitary ℂ) (ω : G × G → unitary ℂ)
        (ρ : ConjugateProjectiveRepresentation (t * r) (fun p => Unitary.toUnits (ω p)) (D := D)),
        IsMixedSymmetric B t r U (fun g => (φ g : ℂ))
          (fun g => (ρ.X g : Matrix (Fin D) (Fin D) ℂ)) ∧
        (letI := parityUnitaryAction t; IsMulCocycle₁ φ) ∧
        (letI := parityUnitaryAction (t * r); IsMulCocycle₂ ω) := by
  obtain ⟨B, ζ, σ, hζ, hgauge, hσ⟩ := exists_isBalanced_gauge_of_isNormal hA
  have hB : Kraus.IsNormal B := isNormal_of_gaugeEquiv ((isNormal_smul_iff hζ A).mpr hA) hgauge
  refine ⟨B, ζ, σ, hζ, hgauge, hB, hσ, ?_⟩
  refine (hsym.of_mpv_eq_smul fun N _ => ⟨ζ ^ N, pow_ne_zero N hζ, fun s => ?_⟩).exists_cocycles
    hB hσ hU hmul
  rw [← hgauge.sameMPV N s]
  exact mpv_smul ζ A s

/-- **The classes are invariants of the state.** Let two balanced normal tensors generate
proportional periodic vectors, and let phases and unitary gauges describe the symmetries on each of
them. Then the one-cocycles of the phases have the same class in `H¹(G, U(1))`, and the factor
systems of the gauges have the same class in `H²(G, U(1))`. In particular the classes do not depend
on the choice of the phases and gauges. Source: arXiv:2011.12127, lines 1122 and 1129. -/
theorem parityUnitaryClass_eq_of_mpv_eq_smul [NeZero D] {A A' : MPSTensor d D}
    {σ σ' : Matrix (Fin D) (Fin D) ℂ} (hA : Kraus.IsNormal A) (hσ : IsBalanced A σ)
    (hA' : Kraus.IsNormal A') (hσ' : IsBalanced A' σ')
    (hsame : ∀ N, 0 < N → ∃ c : ℂ, ∀ s : Fin N → Fin d, mpv A' s = c * mpv A s)
    {φ φ' : G → unitary ℂ} {ω ω' : G × G → unitary ℂ}
    {ρ : ConjugateProjectiveRepresentation (t * r) (fun p => Unitary.toUnits (ω p)) (D := D)}
    {ρ' : ConjugateProjectiveRepresentation (t * r) (fun p => Unitary.toUnits (ω' p)) (D := D)}
    (h : IsMixedSymmetric A t r U (fun g => (φ g : ℂ))
      (fun g => (ρ.X g : Matrix (Fin D) (Fin D) ℂ)))
    (h' : IsMixedSymmetric A' t r U (fun g => (φ' g : ℂ))
      (fun g => (ρ'.X g : Matrix (Fin D) (Fin D) ℂ)))
    (hφ : letI := parityUnitaryAction t; IsMulCocycle₁ φ)
    (hφ' : letI := parityUnitaryAction t; IsMulCocycle₁ φ')
    (hω : letI := parityUnitaryAction (t * r); IsMulCocycle₂ ω)
    (hω' : letI := parityUnitaryAction (t * r); IsMulCocycle₂ ω') :
    parityUnitaryH1Class t φ' hφ' = parityUnitaryH1Class t φ hφ ∧
      parityUnitaryH2Class (t * r) ω' hω' = parityUnitaryH2Class (t * r) ω hω := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hne : ∃ N, 0 < N ∧ ∃ s : Fin N → Fin d, mpv A' s ≠ 0 := by
    obtain ⟨L, hL, hinj⟩ := hA'
    refine ⟨L + 1, L.succ_pos, not_forall_not.1 fun h0 ↦ ?_⟩
    exact mpv_ne_zero_of_isNBlkInjective hinj hL le_rfl (funext fun s ↦ not_not.1 (h0 s))
  obtain ⟨c, hc, Z, hZ⟩ := exists_gaugeEquiv_smul_of_mpv_eq_smul_of_isNormal hA hsame hne
  obtain ⟨hcc, W, hW, hWA⟩ := hσ.exists_unitary_gauge hA hσ' (c := c) (X := Z⁻¹) fun i => by
    rw [hZ, inv_inv, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
  let w (g : G) : Matrix (Fin D) (Fin D) ℂ := parityConjMatrix ((t * r) g) W
  have hw (g : G) : w g ∈ Matrix.unitaryGroup (Fin D) ℂ := parityConjMatrix_mem_unitaryGroup hW _
  have hφ0 (g) : (φ' g : ℂ) ≠ 0 := (Unitary.toUnits (φ' g)).ne_zero
  have hkey (g : G) : (φ' g : ℂ) * c = parityConj (t g) c * φ g ∧
      ∃ u : Units ℂ, W * (ρ'.X g : Matrix (Fin D) (Fin D) ℂ) =
        (u : ℂ) • ((ρ.X g : Matrix (Fin D) (Fin D) ℂ) * w g) := by
    refine unitary_gauge_unique hA (mul_mem hW (ρ'.unitary g)) (mul_mem (ρ.unitary g) (hw g))
      (mul_ne_zero (hφ0 g) hc) fun i => ?_
    have h1 := h' g i
    rw [funext hWA, mixedTensorAction_conjugation, h g i] at h1
    calc _ = (φ' g : ℂ) • ((ρ'.X g : Matrix (Fin D) (Fin D) ℂ)ᴴ * (c • (Wᴴ * A i * W)) *
          (ρ'.X g : Matrix (Fin D) (Fin D) ℂ)) := by
          rw [conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← h1, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          simp only [Matrix.mul_assoc]
          rfl
  constructor
  · refine parityUnitaryH1Class_eq_of_isMulCoboundary₁ t φ' φ hφ' hφ ?_
    refine ⟨⟨c, Unitary.mem_iff.mpr ⟨hcc, by rw [mul_comm]; exact hcc⟩⟩, fun g => ?_⟩
    change parityUnitary (t g) _ / _ = φ' g / φ g
    rw [div_eq_div_iff_mul_eq_mul]
    refine Subtype.ext ?_
    change (parityUnitary (t g) _ : ℂ) * (φ g : ℂ) = (φ' g : ℂ) * c
    rw [parityUnitary_coe, (hkey g).1]
  · choose u hu using fun g => (hkey g).2
    have hwstar (g) : w g * (w g)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hw g)
    have hwstar' (g) : (w g)ᴴ * w g = 1 := Matrix.mem_unitaryGroup_iff'.mp (hw g)
    have hw' (g) : (w g)ᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ :=
      Matrix.mem_unitaryGroup_iff.mpr (by rw [star_eq_conjTranspose, conjTranspose_conjTranspose,
        hwstar'])
    let ρ'' : ConjugateProjectiveRepresentation (t * r) (fun p => Unitary.toUnits (ω' p))
        (D := D) :=
      { X := fun g => Unitary.toUnits ⟨W * (ρ'.X g : Matrix (Fin D) (Fin D) ℂ) * (w g)ᴴ,
          mul_mem (mul_mem hW (ρ'.unitary g)) (hw' g)⟩
        unitary := fun g => mul_mem (mul_mem hW (ρ'.unitary g)) (hw' g)
        map_mul' := fun g k => by
          change W * (ρ'.X g : Matrix (Fin D) (Fin D) ℂ) * (w g)ᴴ *
            parityConjMatrix ((t * r) g) (W * (ρ'.X k : Matrix (Fin D) (Fin D) ℂ) * (w k)ᴴ) =
              (ω' (g, k) : ℂ) • (W * (ρ'.X (g * k) : Matrix (Fin D) (Fin D) ℂ) * (w (g * k))ᴴ)
          have hwk : parityConjMatrix ((t * r) g) (w k)ᴴ = (w (g * k))ᴴ := by
            have h1 : w (g * k) = parityConjMatrix ((t * r) g) (w k) := by
              rw [parityConjMatrix_comp, ← _root_.map_mul]
            rw [h1]
            rcases symmetryParity_cases ((t * r) g) with hp | hp <;> rw [hp]
            · simp
            · ext i j; simp
          rw [parityConjMatrix_mul, parityConjMatrix_mul, hwk]
          calc _ = W * (ρ'.X g : Matrix (Fin D) (Fin D) ℂ) * ((w g)ᴴ * w g) *
                parityConjMatrix ((t * r) g) (ρ'.X k : Matrix (Fin D) (Fin D) ℂ) *
                  (w (g * k))ᴴ := by simp only [Matrix.mul_assoc]; rfl
            _ = W * ((ρ'.X g : Matrix (Fin D) (Fin D) ℂ) *
                parityConjMatrix ((t * r) g) (ρ'.X k : Matrix (Fin D) (Fin D) ℂ)) *
                  (w (g * k))ᴴ := by rw [hwstar', Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by
                rw [ρ'.map_mul, Matrix.mul_smul, Matrix.smul_mul]
                rfl }
    refine parityUnitaryH2Class_eq_of_rephase ρ ρ'' hD u (fun g => ?_) hω hω'
    change W * (ρ'.X g : Matrix (Fin D) (Fin D) ℂ) * (w g)ᴴ = _
    rw [hu, Matrix.smul_mul, Matrix.mul_assoc, hwstar, Matrix.mul_one]

end Classes

end MPSTensor
