/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.CocycleCohomology
public import TNLean.MPS.Symmetry.StringOrder.PhysicalStringAsymptotics

/-!
# The selection rule for string order

Let a tensor be invariant under two unitaries `u` and `w` whose virtual actions `V` and `W` satisfy
`W V = c V W`. If the endpoints of a string of `u` transform under `w` with the phases `α` and `β`,
string order requires `α = c⁻¹` and `β = c`. For an Abelian symmetry group with virtual cocycle `ω`
this is the condition `α(h) = ω(g,h) / ω(h,g)`. In the trivial class only endpoints without charge
give string order.

## References

* arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex`, lines 1178–1188.
-/

public section

open scoped Matrix ComplexOrder MatrixOrder TNOperatorSpace
open Filter

namespace MPSTensor

variable {d D : ℕ}

/-- A symmetry transports the map of an endpoint to the map of the rotated endpoint:
`E_{w† x w}(X) = W E_x(W† X W) W†`. -/
private theorem twistedTransferMap_conj (A : MPSTensor d D) (x w : Matrix (Fin d) (Fin d) ℂ)
    (W : Matrix (Fin D) (Fin D) ℂ) {ν : ℂ} (hν : ‖ν‖ = 1)
    (hInter : ∀ i, ∑ j, w i j • A j = ν • (W * A i * Wᴴ)) (X : Matrix (Fin D) (Fin D) ℂ) :
    twistedTransferMap A (wᴴ * x * w) X = W * twistedTransferMap A x (Wᴴ * X * W) * Wᴴ := by
  have h1 : ∀ i, (∑ j, w i j • A j)ᴴ = star ν • (W * (A i)ᴴ * Wᴴ) := fun i => by
    rw [hInter, Matrix.conjTranspose_smul]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hν' : star ν * ν = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hν]; norm_num
  have h2 : twistedTransferMap A (wᴴ * x * w) X =
      ∑ k, ∑ l, x l k • ((∑ j, w k j • A j) * X * (∑ j, w l j • A j)ᴴ) := by
    simp only [twistedTransferMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_smul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    -- the sums over the letters and over the summation indices of `w† x w` are exchanged
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    ring
  have h3 : W * twistedTransferMap A x (Wᴴ * X * W) * Wᴴ =
      ∑ k, ∑ l, W * (x l k • (A k * (Wᴴ * X * W) * (A l)ᴴ)) * Wᴴ := by
    simp only [twistedTransferMap_apply, Matrix.mul_sum, Matrix.sum_mul]
  rw [h2, h3]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h1, hInter]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [hν', mul_one]

/-- The stationary density is invariant under the virtual action of a symmetry. -/
private theorem trace_stationary_conj [NeZero D] (A : MPSTensor d D)
    (hIrr : IsIrreducibleMap (Kraus.mapLM A)) (hPrim : IsPrimitive (Kraus.mapLM A))
    (Λ : Matrix (Fin D) (Fin D) ℂ) (hΛpos : Λ.PosDef) (hΛtr : Λ.trace = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ) (hNorm : Kraus.mapLM A 1 = 1)
    (w : Matrix (Fin d) (Fin d) ℂ) (hw : wᴴ * w = 1) (W : Matrix (Fin D) (Fin D) ℂ) {ν : ℂ}
    (hW : W * Wᴴ = 1) (hν : ‖ν‖ = 1) (hInter : ∀ i, ∑ j, w i j • A j = ν • (W * A i * Wᴴ))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    (Λ * (W * X * Wᴴ)).trace = (Λ * X).trace := by
  have hW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
  have h1 : ∀ Y, Kraus.mapLM A (W * Y * Wᴴ) = W * Kraus.mapLM A Y * Wᴴ := fun Y => by
    have h := twistedTransferMap_conj A 1 w W hν hInter (W * Y * Wᴴ)
    rw [Matrix.mul_one, hw, twistedTransferMap_one, twistedTransferMap_one] at h
    rw [h]
    congr 3
    calc Wᴴ * (W * Y * Wᴴ) * W = (Wᴴ * W) * Y * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hW', Matrix.one_mul, Matrix.mul_one]
  have h2 : ∀ N : ℕ, (Kraus.mapLM A ^ N) (W * X * Wᴴ) = W * (Kraus.mapLM A ^ N) X * Wᴴ := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih => rw [pow_succ', mul_apply_eq_comp, ih, h1, mul_apply_eq_comp]
  have h3 := canonical_transfer_pow_tendsto_stationary_trace A hIrr hPrim Λ hΛpos hΛtr hΛfix hNorm
  have h4 := ((h3 X).const_mul W).mul_const Wᴴ
  simp only [← h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW] at h4
  have h6 : (Λ * (W * X * Wᴴ)).trace • (1 : Matrix (Fin D) (Fin D) ℂ) = (Λ * X).trace • 1 :=
    tendsto_nhds_unique (h3 (W * X * Wᴴ)) h4
  have h5 := congrFun (congrFun h6 0) 0
  simpa using h5

/-- **The selection rule for string order.** Let `u` and `w` be symmetries of a canonical tensor
with virtual actions `V` and `W`, and `W V = c V W`. If the endpoints transform as
`w† x w = α x` and `w† y w = β y` and there is string order, then `c α = 1` and `β = c`.
Source: arXiv:2011.12127, lines 1181–1188. -/
theorem HasPhysicalStringOrderWith.charge_eq [NeZero D] {A : MPSTensor d D}
    (hIrr : IsIrreducibleMap (Kraus.mapLM A)) (hPrim : IsPrimitive (Kraus.mapLM A))
    {Λ : Matrix (Fin D) (Fin D) ℂ} (hΛpos : Λ.PosDef) (hΛtr : Λ.trace = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ) (hNorm : Kraus.mapLM A 1 = 1)
    {x y u w : Matrix (Fin d) (Fin d) ℂ} {V W : Matrix (Fin D) (Fin D) ℂ} {μ ν α β c : ℂ}
    (hV : V * Vᴴ = 1) (hμ : ‖μ‖ = 1) (hu : ∀ i, ∑ j, u i j • A j = μ • (V * A i * Vᴴ))
    (hw : wᴴ * w = 1)
    (hW : W * Wᴴ = 1) (hν : ‖ν‖ = 1) (hInter : ∀ i, ∑ j, w i j • A j = ν • (W * A i * Wᴴ))
    (hWV : W * V = c • (V * W)) (hx : wᴴ * x * w = α • x) (hy : wᴴ * y * w = β • y)
    (hS : HasPhysicalStringOrderWith A Λ x y u) : c * α = 1 ∧ β = c := by
  have hW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.mp hV
  obtain ⟨hy0, hx0⟩ := (hasPhysicalStringOrderWith_iff_endpoint_coefficients A hIrr hPrim Λ hΛpos
    hΛtr hΛfix hNorm x y u V μ hV hμ hu).mp hS
  have hΛ := trace_stationary_conj A hIrr hPrim Λ hΛpos hΛtr hΛfix hNorm w hw W hW hν hInter
  have hsmul : ∀ (z : Matrix (Fin d) (Fin d) ℂ) (a : ℂ) (Z : Matrix (Fin D) (Fin D) ℂ),
      twistedTransferMap A (a • z) Z = a • twistedTransferMap A z Z := fun z a Z => by
    simp only [twistedTransferMap_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  -- the adjoint relation `V† W = c W V†`
  have hVW : Vᴴ * W = c • (W * Vᴴ) := by
    calc
      Vᴴ * W = Vᴴ * (W * V) * Vᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc W, hV, Matrix.mul_one]
      _ = c • (W * Vᴴ) := by
        rw [hWV, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc Vᴴ, hV', Matrix.one_mul]
  constructor
  · have h1 : c • (Wᴴ * V * W) = V := by
      rw [Matrix.mul_assoc, ← Matrix.mul_smul, ← hWV, ← Matrix.mul_assoc, hW', Matrix.one_mul]
    have h2 : c * α * (Λ * twistedTransferMap A x V).trace =
        (Λ * twistedTransferMap A x V).trace := by
      calc c * α * (Λ * twistedTransferMap A x V).trace
          = c * (Λ * twistedTransferMap A (wᴴ * x * w) V).trace := by
            rw [hx, hsmul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
        _ = c * (Λ * twistedTransferMap A x (Wᴴ * V * W)).trace := by
            rw [twistedTransferMap_conj A x w W hν hInter, hΛ]
        _ = (Λ * twistedTransferMap A x (c • (Wᴴ * V * W))).trace := by
            rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        _ = _ := by rw [h1]
    exact mul_right_cancel₀ hx0 (by rw [h2, one_mul])
  · have h2 : β * (Λ * Vᴴ * twistedTransferMap A y 1).trace =
        c * (Λ * Vᴴ * twistedTransferMap A y 1).trace := by
      calc β * (Λ * Vᴴ * twistedTransferMap A y 1).trace
          = (Λ * Vᴴ * twistedTransferMap A (wᴴ * y * w) 1).trace := by
            rw [hy, hsmul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        _ = (Λ * (Vᴴ * W * twistedTransferMap A y 1 * Wᴴ)).trace := by
            rw [twistedTransferMap_conj A y w W hν hInter, Matrix.mul_one, hW']
            simp only [Matrix.mul_assoc]
        _ = c * (Λ * (W * (Vᴴ * twistedTransferMap A y 1) * Wᴴ)).trace := by
            rw [hVW]
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
              Matrix.mul_assoc]
        _ = _ := by rw [hΛ, Matrix.mul_assoc]
    exact mul_right_cancel₀ hy0 h2

/-- **String order and the cohomology class.** For an Abelian symmetry group with virtual cocycle
`ω`, a string of `U_g` whose endpoints carry the charges `α` and `β`,
`U_h† x U_h = α(h) x` and `U_h† y U_h = β(h) y`, can only give string order if
`α(h) = ω(g,h) / ω(h,g)` and `β(h) = ω(h,g) / ω(g,h)` for all `h`.
Source: arXiv:2011.12127, lines 1181–1188. -/
theorem HasPhysicalStringOrderWith.charge_eq_commPhase {G : Type} [CommGroup G] [NeZero D]
    {A : MPSTensor d D}
    (hIrr : IsIrreducibleMap (Kraus.mapLM A)) (hPrim : IsPrimitive (Kraus.mapLM A))
    {Λ : Matrix (Fin D) (Fin D) ℂ} (hΛpos : Λ.PosDef) (hΛtr : Λ.trace = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ) (hNorm : Kraus.mapLM A 1 = 1)
    {U : G → Matrix (Fin d) (Fin d) ℂ} (hU : ∀ g, (U g)ᴴ * U g = 1)
    {V : G → Matrix (Fin D) (Fin D) ℂ} (hV : ∀ g, V g * (V g)ᴴ = 1) {ω : ScalarCocycle G}
    (hω : ∀ g h, V g * V h = (ω (g, h) : ℂ) • V (g * h)) {θ : G → ℂ} (hθ : ∀ g, ‖θ g‖ = 1)
    (hInter : ∀ g i, ∑ j, U g i j • A j = θ g • (V g * A i * (V g)ᴴ))
    {x y : Matrix (Fin d) (Fin d) ℂ} {α β : G → ℂ}
    (hx : ∀ h, (U h)ᴴ * x * U h = α h • x) (hy : ∀ h, (U h)ᴴ * y * U h = β h • y) {g : G}
    (hS : HasPhysicalStringOrderWith A Λ x y (U g)) (h : G) :
    α h = ω.commPhase g h ∧ β h = ω.commPhase h g := by
  have hWV : V h * V g = (ω.commPhase h g : ℂ) • (V g * V h) := by
    rw [hω, hω, smul_smul, mul_comm g h]
    simp [ScalarCocycle.commPhase]
  obtain ⟨h1, h2⟩ := hS.charge_eq hIrr hPrim hΛpos hΛtr hΛfix hNorm (hV g) (hθ g) (hInter g)
    (hU h) (hV h) (hθ h) (hInter h) hWV (hx h) (hy h)
  refine ⟨?_, h2⟩
  have h3 : ω.commPhase g h = (ω.commPhase h g)⁻¹ := by
    simp [ScalarCocycle.commPhase]
  rw [h3, Units.val_inv_eq_inv_val]
  exact eq_inv_of_mul_eq_one_right h1

/-- **No string order in the trivial class.** If the virtual actions of an Abelian symmetry group
commute, a string whose first endpoint transforms under a nontrivial character gives no string
order. Source: arXiv:2011.12127, lines 1181–1186. -/
theorem not_hasPhysicalStringOrderWith_of_charge_ne_one {G : Type} [CommGroup G] [NeZero D]
    {A : MPSTensor d D}
    (hIrr : IsIrreducibleMap (Kraus.mapLM A)) (hPrim : IsPrimitive (Kraus.mapLM A))
    {Λ : Matrix (Fin D) (Fin D) ℂ} (hΛpos : Λ.PosDef) (hΛtr : Λ.trace = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ) (hNorm : Kraus.mapLM A 1 = 1)
    {U : G → Matrix (Fin d) (Fin d) ℂ} (hU : ∀ g, (U g)ᴴ * U g = 1)
    {V : G → Matrix (Fin D) (Fin D) ℂ} (hV : ∀ g, V g * (V g)ᴴ = 1)
    (hcomm : ∀ g h, V g * V h = V h * V g) {θ : G → ℂ} (hθ : ∀ g, ‖θ g‖ = 1)
    (hInter : ∀ g i, ∑ j, U g i j • A j = θ g • (V g * A i * (V g)ᴴ))
    {x y : Matrix (Fin d) (Fin d) ℂ} {α β : G → ℂ}
    (hx : ∀ h, (U h)ᴴ * x * U h = α h • x) (hy : ∀ h, (U h)ᴴ * y * U h = β h • y)
    (hα : α ≠ 1) (g : G) :
    ¬ HasPhysicalStringOrderWith A Λ x y (U g) := fun hS =>
  hα <| funext fun h => by
    simpa using (hS.charge_eq hIrr hPrim hΛpos hΛtr hΛfix hNorm (hV g) (hθ g) (hInter g) (hU h)
      (hV h) (hθ h) (hInter h) ((hcomm h g).trans (one_smul ℂ _).symm) (hx h) (hy h)).1

end MPSTensor
