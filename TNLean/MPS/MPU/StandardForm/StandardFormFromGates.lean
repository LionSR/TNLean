/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardFormCircuit
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGates
import QICLean.Analysis.Isometry.UnitaryKronecker
import QICLean.Analysis.Topology.MatrixGroupJoined

/-!
# Constructing a standard-form MPU from its two gates

Given the ordered gates from the two Margolus layers, a virtual index
records one physical output and one right intermediate coordinate.
The first half factor is the corresponding matrix unit; the second is
an entry of the shifted gate. Their contraction is exactly that gate.
This constructs the open tensor, rather than assuming an auxiliary
factorization. The existing supplied standard-form circuit theorem
then proves its periodic unitarity, including the one-block ring.

The physical alphabet is the ordered pair of original sites. Thus this
constructor implements the second blocking in the QCA-to-MPU direction.
It does not assert equality with an unblocked automorphism.

Source: CPSV17, arXiv:1703.09188, equations uu, vdagger and StandardForm,
lines 532--543 and 603--622; Appendix, line 2308. The gate input comes
from Schumacher--Werner, arXiv:quant-ph/0405174, equations bruleU and bruleV.
-/

@[expose] public section

open Matrix
open scoped BigOperators Kronecker

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}

/-- An enumeration of the pairs of a physical label and a bond label. -/
noncomputable def gateBondEquiv (α : Type*) [Fintype α] (r : ℕ) :
    α × Fin r ≃ Fin (Fintype.card α * r) :=
  (Equiv.prodCongr (Fintype.equivFin α) (Equiv.refl (Fin r))).trans finProdFinEquiv

/-- The right half of a gate: it copies its bond label together with the physical label. -/
noncomputable def gateHalfRight :
    Matrix (α × Fin (Fintype.card α * r)) (Fin r) ℂ :=
  fun p s => if p.2 = gateBondEquiv α r (p.1, s) then 1 else 0

/-- The left half of a gate: the entries of `v` with one physical label carried by the bond. -/
noncomputable def gateHalfLeft
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) :
    Matrix (Fin (Fintype.card α * r) × α) (Fin ℓ) ℂ :=
  fun p t => v (((gateBondEquiv α r).symm p.1).1, p.2)
    (((gateBondEquiv α r).symm p.1).2, t)

/-- The explicit two-site tensor obtained from the unshifted gate
\(u:\mathbb C^d\otimes\mathbb C^d\to\mathbb C^\ell\otimes\mathbb C^r\)
and shifted gate
\(v:\mathbb C^r\otimes\mathbb C^\ell\to\mathbb C^d\otimes\mathbb C^d\).
Its constructed virtual space has dimension \(dr\).
Source: CPSV17, StandardForm, lines 603--617; Appendix, line 2308. -/
noncomputable def standardFormTensorOfGates
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) :
    MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin (Fintype.card α * r)) :=
  fun (i, j) a c => ∑ t : Fin ℓ, ∑ s : Fin r,
    gateHalfLeft v (a, i 0) t *
      u (t, s) (j 0, j 1) *
        gateHalfRight (i 1, c) s

/-- Any two ordered unitary gates supply an actual tensor and the single
public two-site standard-form witness. All half factors are constructed;
no factorization or MPU hypothesis is supplied.
Source: CPSV17, StandardForm and SF, lines 603--622; Appendix, line 2308. -/
noncomputable def standardFormTensorOfGatesData [Nonempty α] [NeZero ℓ] [NeZero r]
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween) :
    TwoSiteStandardFormData (standardFormTensorOfGates u v) u v where
  phys_nonempty := inferInstance
  bond_pos := Nat.mul_pos Fintype.card_pos (NeZero.pos r)
  left_pos := NeZero.pos ℓ
  right_pos := NeZero.pos r
  X₁ := gateHalfRight
  X₂ := gateHalfLeft v
  u_unitary := hu
  v_unitary := hv
  v_apply := by
    intro i₁ i₂ s t
    simp [gateHalfRight, gateHalfLeft]
  W_apply := by
    intro i j a c
    rfl

/-- The tensor built from two unitary gates generates an MPU. Periodic
unitarity is a conclusion, rather than a constructor hypothesis.
Source: CPSV17, StandardForm, lines 603--622; Appendix, line 2308. -/
theorem isMPU_standardFormTensorOfGates [Nonempty α] [NeZero ℓ] [NeZero r]
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween) :
    IsMPU (standardFormTensorOfGates u v) :=
  TwoSiteStandardFormData.isMPU (standardFormTensorOfGates u v) u v
    (standardFormTensorOfGatesData u v hu hv)

omit [DecidableEq α] in
/-- The tensor built from two gates depends continuously on the gates.
Source: CPSV17, StandardForm, lines 603--622, and the interpolation in the
proof of Theorem `IndexTh` (iv), lines 857--865. -/
theorem continuous_standardFormTensorOfGates {X : Type*} [TopologicalSpace X]
    {u : X → Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : X → Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x ↦ standardFormTensorOfGates (u x) (v x) := by
  unfold standardFormTensorOfGates gateHalfLeft gateHalfRight
  fun_prop

/-- **Standard-form tensors with gates of equal dimensions are joined through
matrix product unitaries.** For two pairs of unitary gates with the same input
and output dimensions, the tensors built from them are joined by a continuous
path of tensors of the same bond dimension, each built from a pair of unitary
gates and hence generating an MPU.

Source: arXiv:1703.09188, proof of Theorem `IndexTh` (iv), "if", lines
857--865: "the corresponding \(u\) and \(v\) … have the same input and output
dimensions, so that they can be smoothly connected to each other"; the
standard form is equation `StandardForm`, lines 603--622. -/
theorem joinedIn_standardFormTensorOfGates [Nonempty α] [NeZero ℓ] [NeZero r]
    {u₀ u₁ : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v₀ v₁ : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (hu₀ : u₀.IsUnitaryBetween) (hu₁ : u₁.IsUnitaryBetween)
    (hv₀ : v₀.IsUnitaryBetween) (hv₁ : v₁.IsUnitaryBetween) :
    JoinedIn {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin (Fintype.card α * r)) | IsMPU W}
      (standardFormTensorOfGates u₀ v₀) (standardFormTensorOfGates u₁ v₁) := by
  obtain ⟨γu, hγu⟩ := hu₀.joinedIn hu₁
  obtain ⟨γv, hγv⟩ := hv₀.joinedIn hv₁
  refine ⟨⟨⟨fun t ↦ standardFormTensorOfGates (γu t) (γv t),
    continuous_standardFormTensorOfGates γu.continuous γv.continuous⟩,
    by simp, by simp⟩, fun t ↦ ?_⟩
  exact isMPU_standardFormTensorOfGates _ _ (hγu t) (hγv t)

/-- At every positive length, the constructed tensor is exactly the
unshifted \(u\) layer followed by the shifted \(v\) layer, in the original
ordered physical pair coordinates. This reuses the general supplied
standard-form contraction, including its periodic seam.
Source: CPSV17, StandardForm, lines 603--622; Appendix, line 2308. -/
theorem mpo_standardFormTensorOfGates [Nonempty α] [NeZero ℓ] [NeZero r]
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (N : ℕ) [NeZero N] :
    Matrix.reindex (twoSitePairConfigEquiv α N).symm
        (twoSitePairConfigEquiv α N).symm (mpo (standardFormTensorOfGates u v) N) =
      twoSiteShiftedLayer (N := N) v * twoSiteUnshiftedLayer (N := N) u :=
  TwoSiteStandardFormData.mpo_eq_shifted_mul_unshifted
    (standardFormTensorOfGates u v) u v (standardFormTensorOfGatesData u v hu hv)

/-- Cancelling changes of the intermediate Margolus bases preserve every
positive-length periodic operator of the constructed tensor.
Source: Schumacher--Werner, equations bruleU and bruleV, lines 1003--1041;
CPSV17, FundamentalMPU, lines 624--646. -/
theorem mpo_standardFormTensorOfGates_eq_of_gate_gauges
    [Nonempty α] [NeZero ℓ] [NeZero r]
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (x : Matrix.unitaryGroup (Fin ℓ) ℂ) (y : Matrix.unitaryGroup (Fin r) ℂ)
    (N : ℕ) [NeZero N] :
    mpo (standardFormTensorOfGates u v) N =
      mpo (standardFormTensorOfGates
        (((x : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ (y : Matrix (Fin r) (Fin r) ℂ)) * u)
        (v * (star (y : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ
          star (x : Matrix (Fin ℓ) (Fin ℓ) ℂ)))) N := by
  let S := standardFormTensorOfGatesData u v hu hv
  have hx : (x : Matrix (Fin ℓ) (Fin ℓ) ℂ).IsUnitaryBetween :=
    (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr x.prop
  have hy : (y : Matrix (Fin r) (Fin r) ℂ).IsUnitaryBetween :=
    (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr y.prop
  have hxstar : (star (x : Matrix (Fin ℓ) (Fin ℓ) ℂ)).IsUnitaryBetween := by
    simpa only [Matrix.star_eq_conjTranspose] using hx.conjTranspose _
  have hystar : (star (y : Matrix (Fin r) (Fin r) ℂ)).IsUnitaryBetween := by
    simpa only [Matrix.star_eq_conjTranspose] using hy.conjTranspose _
  have hu' := (hx.kronecker _ _ hy).mul _ _ hu
  have hv' := hv.mul _ _ (hystar.kronecker _ _ hxstar)
  exact S.mpo_eq_of_gate_gauges x y (standardFormTensorOfGatesData _ _ hu' hv')

/-- Schumacher--Werner's second gate has intermediate order
\((\ell,r)\). Cirac's shifted gate has order \((r,\ell)\), so its
columns are transported by the explicit product-factor swap.
Source: Schumacher--Werner, bruleV; CPSV17, vdagger, lines 532--543. -/
def margolusShiftedGate
    (V : Matrix (α × α) (Fin ℓ × Fin r) ℂ) :
    Matrix (α × α) (Fin r × Fin ℓ) ℂ :=
  Matrix.reindex (Equiv.refl _) (Equiv.prodComm _ _) V

/-- The generalized Margolus gates construct a positive-bond MPU with a
supplied literal standard form, and its periodic operator is their
alternating circuit. The physical alphabet is the ordered pair of
original sites, so this is the second blocking of the converse theorem.
Equality with a chosen QCA still requires that QCA's actual local action.
Source: CPSV17, Appendix, line 2308; StandardForm and SF, lines 603--622;
Schumacher--Werner, bruleU and bruleV, lines 980--1001. -/
theorem exists_standardFormTensor_of_margolus_gates [Nonempty α] [NeZero ℓ] [NeZero r]
    (U : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (V : Matrix (α × α) (Fin ℓ × Fin r) ℂ)
    (hU : U.IsUnitaryBetween) (hV : V.IsUnitaryBetween) :
    ∃ (D : ℕ) (_hD : 0 < D) (W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D))
      (_S : TwoSiteStandardFormData W U (margolusShiftedGate V)),
      IsMPU W ∧ ∀ (N : ℕ) (_hN : 0 < N),
        letI : NeZero N := ⟨Nat.ne_of_gt _hN⟩
        Matrix.reindex (twoSitePairConfigEquiv α N).symm
            (twoSitePairConfigEquiv α N).symm (mpo W N) =
          twoSiteShiftedLayer (N := N) (margolusShiftedGate V) *
            twoSiteUnshiftedLayer (N := N) U := by
  have hv : (margolusShiftedGate V).IsUnitaryBetween :=
    hV.reindex V (Equiv.refl _) (Equiv.prodComm _ _)
  refine ⟨Fintype.card α * r, Nat.mul_pos Fintype.card_pos (NeZero.pos r),
    standardFormTensorOfGates U (margolusShiftedGate V),
    standardFormTensorOfGatesData U _ hU hv,
    isMPU_standardFormTensorOfGates U _ hU hv, ?_⟩
  intro N hN
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  exact mpo_standardFormTensorOfGates U _ hU hv N

end MPOTensor
