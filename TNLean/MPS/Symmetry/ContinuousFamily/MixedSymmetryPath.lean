/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.OnSite.MixedSymmetryClasses
public import TNLean.MPS.Symmetry.Projective.SemilinearPathInvariance
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UnitInterval
import QICLean.Algebra.Unitary.IsometricFrameEmbedding
import TNLean.MPS.FundamentalTheorem.InjectivePhase
import TNLean.MPS.Symmetry.ContinuousFamily.GaugePath
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness

/-!
# The classes with time reversal and reflection are constant along a path

Let `A_s`, `s ∈ [0,1]`, be a continuous path of normal tensors of fixed bond dimension whose states
are invariant under a group of on-site unitaries combined with time reversal and reflection. The
classes in `H¹(G, U(1))` and `H²(G, U(1))` of the state at `s = 0` equal those at `s = 1`.

The gauges of `A_s` need not be unitary. For a general gauge `Z` time reversal acts by `Z ↦ Z̄` and
reflection by `Z ↦ (Z⁻¹)ᵀ`, and the gauges of the symmetries form a projective representation
twisted by these actions, which can be chosen continuous in `s`. At the end points it is compared
with the unitary gauges of the balanced tensors.

**Scope restriction (fixed bond dimension):** the path consists of tensors of one bond dimension.
The classes along a gapped path of Hamiltonians, whose ground states may need any bond dimension,
are treated only for on-site symmetries (`MPSTensor.cohomologousTo_of_gappedPath`). See
`docs/paper-gaps/rmp_mixed_symmetry_path_scope.tex`.

Source: arXiv:2011.12127, Section III.A, lines 1114–1161; arXiv:1010.3732, Section II.F.2.
-/

public section

open Matrix MPTensor SymmetryParity ConjugateProjectiveRepresentation groupCohomology

namespace MPSTensor

variable {d D : ℕ}

/-- Transport of an arbitrary gauge through an on-site action with time reversal and reflection. -/
theorem mixedTensorAction_gauge (A : MPSTensor d D) (U : Matrix (Fin d) (Fin d) ℂ)
    (t r : SymmetryParity) (Z : GL (Fin D) ℂ) (z : ℂ) (i : Fin d) :
    mixedTensorAction (fun j => z • (Z⁻¹.val * A j * Z.val)) U t r i =
      parityConj t z • ((gaugeAct t r Z)⁻¹.val * mixedTensorAction A U t r i *
        (gaugeAct t r Z).val) := by
  simp only [mixedTensorAction, symmetryLetter_smul, symmetryLetter_gauge, Matrix.mul_sum,
    Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

private theorem smul_mul_gl (u : ℂˣ) (X Y : GL (Fin D) ℂ) : u • X * Y = u • (X * Y) :=
  Units.ext (by simp [Units.smul_def])

private theorem mul_smul_gl (u : ℂˣ) (X Y : GL (Fin D) ℂ) : X * u • Y = u • (X * Y) :=
  Units.ext (by simp [Units.smul_def])

private theorem smul_gl_injective [NeZero D] (X : GL (Fin D) ℂ) :
    Function.Injective fun u : ℂˣ => u • X := by
  intro u v h
  have h1 : u • (1 : GL (Fin D) ℂ) = v • 1 := by
    simpa only [smul_mul_gl, mul_inv_cancel] using congrArg (· * X⁻¹) h
  refine Units.ext ?_
  simpa [Units.smul_def] using congrArg (fun Y : GL (Fin D) ℂ => Y.val 0 0) h1

/-- The phase of a nonzero complex number. -/
private noncomputable def phase : ℂˣ →* unitary ℂ where
  toFun z := ⟨(z : ℂ) / ‖(z : ℂ)‖, by
    have h : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simp
    rw [Unitary.mem_iff_star_mul_self, star_div₀, Complex.star_def,
      Complex.conj_ofReal, div_mul_div_comm, Complex.conj_mul', ← pow_two,
      div_self (pow_ne_zero 2 h)]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' z w := Subtype.ext (by simp [mul_div_mul_comm])

private theorem phase_toUnits (z : unitary ℂ) : phase (Unitary.toUnits z) = z :=
  Subtype.ext (by simp [phase])

private theorem phase_scalarAct (t r : SymmetryParity) (z : ℂˣ) :
    phase (scalarAct t r z) = parityUnitary (t * r) (phase z) := by
  have h (z : ℂˣ) : phase (Units.map (parityConj t : ℂ →* ℂ) z) = parityUnitary t (phase z) := by
    refine Subtype.ext ?_
    rw [parityUnitary_coe]
    rcases symmetryParity_cases t with rfl | rfl <;> simp [phase]
  rcases symmetryParity_cases r with rfl | rfl
  · simp only [scalarAct, ite_true, MonoidHom.comp_apply, MonoidHom.id_apply, h, _root_.mul_one]
  · simp only [scalarAct, oddParity_ne_one, ite_false, MonoidHom.comp_apply, h, invMonoidHom_apply,
      _root_.map_inv]
    refine Subtype.ext ?_
    change star (parityUnitary t (phase z) : ℂ) = _
    rw [parityUnitary_coe, parityUnitary_coe, parityConj_mul, parityConj_odd]
    rcases symmetryParity_cases t with rfl | rfl <;> simp

variable {G : Type} [Group G] {t r : G →* SymmetryParity} {U : G → Matrix (Fin d) (Fin d) ℂ}

/-- Two gauges of a normal tensor with nonzero factors agree up to a scalar, and the factors are
equal. -/
private theorem units_gauge_unique [NeZero D] {A : MPSTensor d D} (hA : Kraus.IsNormal A)
    {X Y : GL (Fin D) ℂ} {a b : ℂˣ}
    (h : ∀ i, (a : ℂ) • (X⁻¹.val * A i * X.val) = (b : ℂ) • (Y⁻¹.val * A i * Y.val)) :
    a = b ∧ ∃ u : ℂˣ, X = u • Y := by
  obtain ⟨h1, u, hu⟩ := gauge_phase_unique_of_isNormal hA (X := X) (Y := Y) (c := (a⁻¹ * b : ℂˣ))
    fun i => by
      rw [Units.val_mul, mul_smul, ← h, smul_smul, Units.inv_mul, one_smul]
  exact ⟨inv_mul_eq_one.mp (Units.ext h1), u, Units.ext hu⟩

/-- Factors and gauges of the symmetries on a normal tensor compose as a one-cocycle and as a
twisted projective representation. -/
private theorem gauge_comp [NeZero D] {A : MPSTensor d D} (hA : Kraus.IsNormal A)
    (hmul : ∀ g h, U (g * h) = U g * parityConjMatrix (t g) (U h))
    {φ : G → ℂˣ} {V : G → GL (Fin D) ℂ}
    (h : ∀ g i, mixedTensorAction A (U g) (t g) (r g) i =
      (φ g : ℂ) • ((V g)⁻¹.val * A i * (V g).val)) (g k : G) :
    φ (g * k) = scalarAct (t g) 1 (φ k) * φ g ∧
      ∃ u : ℂˣ, V g * gaugeAct (t g) (r g) (V k) = u • V (g * k) := by
  have h1 := units_gauge_unique hA (X := V g * gaugeAct (t g) (r g) (V k)) (Y := V (g * k))
    (a := scalarAct (t g) 1 (φ k) * φ g) (b := φ (g * k)) fun i => by
      rw [← h, hmul, _root_.map_mul, _root_.map_mul, ← mixedTensorAction_comp, funext (h k),
        mixedTensorAction_gauge, h, Matrix.mul_smul, Matrix.smul_mul, smul_smul, _root_.mul_inv_rev]
      simp only [Units.val_mul, Matrix.mul_assoc]
      rfl
  exact ⟨h1.1.symm, h1.2⟩

/-- The classes of unitary data on a tensor `B` that is a gauge transform of a multiple of `A`,
compared with arbitrary data on `A`. -/
private theorem compare_data [NeZero D] {A B : MPSTensor d D} (hA : Kraus.IsNormal A)
    {c : ℂˣ} {Z : GL (Fin D) ℂ} (hB : ∀ i, B i = (c : ℂ) • (Z⁻¹.val * A i * Z.val))
    {φ φ' : G → ℂˣ} {V V' : G → GL (Fin D) ℂ} {ω ω' : G → G → ℂˣ}
    (h : ∀ g i, mixedTensorAction A (U g) (t g) (r g) i =
      (φ g : ℂ) • ((V g)⁻¹.val * A i * (V g).val))
    (h' : ∀ g i, mixedTensorAction B (U g) (t g) (r g) i =
      (φ' g : ℂ) • ((V' g)⁻¹.val * B i * (V' g).val))
    (hω : ∀ g k, V g * gaugeAct (t g) (r g) (V k) = ω g k • V (g * k))
    (hω' : ∀ g k, V' g * gaugeAct (t g) (r g) (V' k) = ω' g k • V' (g * k)) :
    (∀ g, φ' g * c = scalarAct (t g) 1 c * φ g) ∧ ∃ u : G → ℂˣ, ∀ g k,
      ω' g k = u g * scalarAct (t g) (r g) (u k) * (u (g * k))⁻¹ * ω g k := by
  have key (g : G) := units_gauge_unique hA (X := Z * V' g) (Y := V g * gaugeAct (t g) (r g) Z)
    (a := φ' g * c) (b := scalarAct (t g) 1 c * φ g) fun i => by
      have h1 := h' g i
      rw [funext hB, mixedTensorAction_gauge, h] at h1
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at h1
      simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc] at h1 ⊢
      exact h1.symm
  refine ⟨fun g => (key g).1, ?_⟩
  choose u hu using fun g => (key g).2
  refine ⟨u, fun g k => ?_⟩
  have h1 : (u g * scalarAct (t g) (r g) (u k) * ω g k) •
      (V (g * k) * gaugeAct (t (g * k)) (r (g * k)) Z) =
        (ω' g k * u (g * k)) • (V (g * k) * gaugeAct (t (g * k)) (r (g * k)) Z) := by
    calc _ = u g • (V g * gaugeAct (t g) (r g) (u k • (V k * gaugeAct (t k) (r k) Z))) := by
          rw [gaugeAct_smul, _root_.map_mul (gaugeAct _ _), gaugeAct_comp, mul_smul_gl,
            ← _root_.mul_assoc, hω, smul_mul_gl, smul_smul, smul_smul, _root_.map_mul t,
            _root_.map_mul r, _root_.mul_assoc]
      _ = Z * (V' g * gaugeAct (t g) (r g) (V' k)) := by
          rw [← hu, _root_.map_mul (gaugeAct _ _), ← _root_.mul_assoc, ← smul_mul_gl, ← hu]
          simp only [_root_.mul_assoc]
      _ = _ := by rw [hω', mul_smul_gl, hu, smul_smul]
  have h2 := smul_gl_injective _ h1
  rw [mul_right_comm, eq_mul_inv_of_mul_eq h2.symm]

/-- **The classes with time reversal and reflection are constant along a path.** Let `A s`,
`s ∈ [0,1]`, be a continuous path of normal tensors of fixed bond dimension whose states are
invariant under a finite group of unitary on-site symmetries combined with time reversal and
reflection. Let the normal tensors `B` and `B'` generate the states of `A 0` and `A 1`, up to
factors, and let phases and unitary gauges describe the symmetries on them, as in
`IsMixedSymmetricState.exists_isBalanced_cocycles`. Then the classes of the phases in
`H¹(G, U(1))` agree, and so do the classes of the factor systems in `H²(G, U(1))`.
Source: arXiv:2011.12127, lines 1114–1161. -/
theorem parityUnitaryClass_eq_of_continuous_path [Finite G] [NeZero D]
    {A : unitInterval → MPSTensor d D} (hA : Continuous A) (hN : ∀ s, Kraus.IsNormal (A s))
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hmul : ∀ g h, U (g * h) = U g * parityConjMatrix (t g) (U h))
    (hsym : ∀ s, IsMixedSymmetricState t r U (A s))
    {B B' : MPSTensor d D} (hB : Kraus.IsNormal B) (hB' : Kraus.IsNormal B')
    (h0 : ∀ N, 0 < N → ∃ c : ℂ, ∀ s : Fin N → Fin d, mpv B s = c * mpv (A 0) s)
    (h1 : ∀ N, 0 < N → ∃ c : ℂ, ∀ s : Fin N → Fin d, mpv B' s = c * mpv (A 1) s)
    {φ φ' : G → unitary ℂ} {ω ω' : G × G → unitary ℂ}
    {ρ : ConjugateProjectiveRepresentation (t * r) (fun p => Unitary.toUnits (ω p)) (D := D)}
    {ρ' : ConjugateProjectiveRepresentation (t * r) (fun p => Unitary.toUnits (ω' p)) (D := D)}
    (h : IsMixedSymmetric B t r U (fun g => (φ g : ℂ))
      (fun g => (ρ.X g : Matrix (Fin D) (Fin D) ℂ)))
    (h' : IsMixedSymmetric B' t r U (fun g => (φ' g : ℂ))
      (fun g => (ρ'.X g : Matrix (Fin D) (Fin D) ℂ)))
    (hφ : letI := parityUnitaryAction t; IsMulCocycle₁ φ)
    (hφ' : letI := parityUnitaryAction t; IsMulCocycle₁ φ')
    (hω : letI := parityUnitaryAction (t * r); IsMulCocycle₂ ω)
    (hω' : letI := parityUnitaryAction (t * r); IsMulCocycle₂ ω') :
    parityUnitaryH1Class t φ' hφ' = parityUnitaryH1Class t φ hφ ∧
      parityUnitaryH2Class (t * r) ω' hω' = parityUnitaryH2Class (t * r) ω hω := by
  -- continuous factors and gauges along the path
  have hact (g : G) : Continuous fun s => mixedTensorAction (A s) (U g) (t g) (r g) := by
    refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
    have hj : Continuous fun s => A s j := (continuous_apply j).comp hA
    have hl : Continuous fun s => symmetryLetter (t g) (r g) (A s j) := by
      rcases symmetryParity_cases (t g) with ht | ht <;>
        rcases symmetryParity_cases (r g) with hr | hr <;> rw [ht, hr]
      · simpa using hj
      · simpa using hj.matrix_transpose
      · simpa using hj.matrix_map continuous_star
      · simpa using hj.matrix_conjTranspose
    exact hl.const_smul (U g i j)
  choose f V hf hV hVA using fun g => exists_continuous_gauge_path hA (hact g) hN
    fun s => (hsym s).exists_gauge (hN s) hU hmul g
  choose η hη using fun s g k => (gauge_comp (hN s) hmul (fun g => hVA g s) g k).2
  have hf1 (s g k) := (gauge_comp (hN s) hmul (fun g => hVA g s) g k).1
  obtain ⟨ξ, hξ⟩ := exists_factor_eq_of_continuous_path (t := t) (r := r)
    (V := fun s g => V g s) hV hη
  obtain ⟨e, he⟩ := exists_eq_of_continuous_path (t := t) (r := fun _ => 1)
    (φ := fun s g => f g s) hf hf1
  -- comparison at the end points
  have hend {s : unitInterval} {B : MPSTensor d D} (hB : Kraus.IsNormal B)
      (h0 : ∀ N, 0 < N → ∃ c : ℂ, ∀ x : Fin N → Fin d, mpv B x = c * mpv (A s) x)
      {φ : G → unitary ℂ} {ω : G × G → unitary ℂ}
      {ρ : ConjugateProjectiveRepresentation (t * r) (fun p => Unitary.toUnits (ω p)) (D := D)}
      (h : IsMixedSymmetric B t r U (fun g => (φ g : ℂ))
        (fun g => (ρ.X g : Matrix (Fin D) (Fin D) ℂ))) :
      ∃ (c : ℂˣ) (u : G → ℂˣ),
        (∀ g, Unitary.toUnits (φ g) * c = scalarAct (t g) 1 c * f g s) ∧
        ∀ g k, Unitary.toUnits (ω (g, k)) =
          u g * scalarAct (t g) (r g) (u k) * (u (g * k))⁻¹ * η s g k := by
    have hne : ∃ N, 0 < N ∧ ∃ x : Fin N → Fin d, mpv B x ≠ 0 := by
      obtain ⟨L, hL, hinj⟩ := hB
      refine ⟨L + 1, L.succ_pos, not_forall_not.1 fun h0 ↦ ?_⟩
      exact mpv_ne_zero_of_isNBlkInjective hinj hL le_rfl (funext fun s ↦ not_not.1 (h0 s))
    obtain ⟨c, hc, Z, hZ⟩ := exists_gaugeEquiv_smul_of_mpv_eq_smul_of_isNormal (hN s) h0 hne
    obtain ⟨h1, u, hu⟩ := compare_data (U := U) (hN s) (B := B) (c := Units.mk0 c hc) (Z := Z⁻¹)
      (fun i => by rw [hZ, inv_inv, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]; rfl)
      (φ := fun g => f g s) (φ' := fun g => Unitary.toUnits (φ g)) (V := fun g => V g s)
      (V' := ρ.X) (ω := η s) (ω' := fun g k => Unitary.toUnits (ω (g, k)))
      (fun g => hVA g s) (fun g i => by
        rw [Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup (ρ.X g) (ρ.unitary g)]
        exact h g i) (hη s) (fun g k => Units.ext (by
          rw [Units.val_mul, gaugeAct_of_unitary _ _ (ρ.unitary k)]
          exact ρ.map_mul g k))
    exact ⟨_, u, h1, hu⟩
  obtain ⟨c, u, hc, hu⟩ := hend hB h0 h
  obtain ⟨c', u', hc', hu'⟩ := hend hB' h1 h'
  constructor
  · refine parityUnitaryH1Class_eq_of_isMulCoboundary₁ t φ' φ hφ' hφ
      ⟨phase (c' * e⁻¹ * c⁻¹), fun g => ?_⟩
    change parityUnitary (t g) _ / _ = φ' g / φ g
    have h2 := phase_scalarAct (t g) 1 (c' * e⁻¹ * c⁻¹)
    rw [_root_.mul_one] at h2
    rw [← h2, ← phase_toUnits (φ' g), ← phase_toUnits (φ g), ← map_div, ← map_div]
    congr 1
    rw [eq_mul_inv_of_mul_eq (hc' g), eq_mul_inv_of_mul_eq (hc g), eq_mul_inv_of_mul_eq (he g)]
    simp only [_root_.map_mul, _root_.map_inv]
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_div_eq_div_val]
    field_simp
  · refine parityUnitaryH2Class_eq_of_isMulCoboundary₂ (t * r) ω' ω hω' hω
      ⟨fun g => phase (u' g * ξ g * (u g)⁻¹), fun g k => ?_⟩
    change parityUnitary (t g * r g) _ / _ * _ = ω' (g, k) / ω (g, k)
    rw [← phase_scalarAct, ← phase_toUnits (ω' (g, k)), ← phase_toUnits (ω (g, k)), ← map_div,
      ← map_div, ← _root_.map_mul]
    congr 1
    rw [hu, hu', hξ]
    simp only [_root_.map_mul, _root_.map_inv]
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_div_eq_div_val]
    field_simp

end MPSTensor
