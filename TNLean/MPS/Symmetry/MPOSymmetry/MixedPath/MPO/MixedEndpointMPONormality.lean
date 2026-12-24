/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointMPO
public import TNLean.MPS.CanonicalForm.SimpleMPU.GroupRepresentation
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.Operator.Boundary.BoundaryTransport
import QICLean.Algebra.Matrix.MatrixSingleSpan
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.ArbitraryPhysicalMixedHermitianGauge
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Injectivity of the mixed endpoint MPO

The actual mixed MPO is injective after blocking three sites when both
endpoint MPOs are injective and their action maps are biorthogonal with
positive common multiplicity. Endpoint injectivity supplies every diagonal
matrix unit in the one-letter span. Biorthogonality supplies a nonzero
coefficient in each cross corner. Sandwiching such a coefficient between
diagonal matrix units supplies the cross matrix units in the three-letter
span; diagonal units can be padded to the same length.

When the common action multiplicity is one (`m = 1`), the mixed MPO is
already one-site injective whenever both endpoint MPOs and both
square-physical endpoint MPS tensors are one-site injective with exact
actions: each crossed corner is spanned by outer products `w_{k,r} v_{s,l}ᵀ`
of synthesis and analysis slices, and endpoint injectivity forces both vector
families to span their respective bond spaces. In particular this holds for
every group MPO symmetry family, where every action has multiplicity one.

Source context: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3,
`eq:orthoV` and the mixed-MPO discussion in `REsubmission.tex`, lines
1687–1689, together with `docs/paper-gaps/glm23_mixed_operator_one_site_injectivity.tex`.
The general one-site claim fails for `m ≥ 2`; three-site injectivity holds
for arbitrary positive multiplicity, and one-site injectivity survives at
`m = 1`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor.MPOSymmetry

variable {D₀ D₁ χ₀ χ₁ m : ℕ}

private theorem cross_contraction_retract
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hret₀ : ∀ μ, V₀ μ * W₀ μ = 1)
    (hret₁ : ∀ μ, V₁ μ * W₁ μ = 1)
    (horth₀ : ∀ μ ν, μ ≠ ν → V₀ μ * W₀ ν = 0)
    (ν : Fin m) (X : Matrix (Fin D₀) (Fin D₁) ℂ) :
    V₀ ν * (∑ μ, W₀ μ * X * V₁ μ) * W₁ ν = X := by
  classical
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have hterm (μ : Fin m) :
      V₀ ν * (W₀ μ * X * V₁ μ) * W₁ ν =
        (V₀ ν * W₀ μ) * X * (V₁ μ * W₁ ν) := by
    simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_eq_single ν]
  · simp only [hret₀, hret₁, Matrix.one_mul, Matrix.mul_one]
  · intro μ _ hμ
    simp only [horth₀ ν μ hμ.symm, Matrix.zero_mul]
  · simp

private theorem exists_cross_entry_ne_zero
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hm : 0 < m)
    (hret₀ : ∀ μ, V₀ μ * W₀ μ = 1)
    (hret₁ : ∀ μ, V₁ μ * W₁ μ = 1)
    (horth₀ : ∀ μ ν, μ ≠ ν → V₀ μ * W₀ ν = 0) :
    ∃ (r : Fin D₀) (s : Fin D₁) (α : Fin χ₀) (k : Fin D₀)
      (β : Fin χ₁) (l : Fin D₁),
      (∑ μ, W₀ μ (finProdFinEquiv (α, k)) r *
        V₁ μ s (finProdFinEquiv (β, l))) ≠ 0 := by
  classical
  let r : Fin D₀ := ⟨0, hD₀⟩
  let s : Fin D₁ := ⟨0, hD₁⟩
  let B : Matrix (Fin (χ₀ * D₀)) (Fin (χ₁ * D₁)) ℂ :=
    ∑ μ, W₀ μ * Matrix.single r s (1 : ℂ) * V₁ μ
  have hB : B ≠ 0 := by
    intro hzero
    have h := cross_contraction_retract V₀ V₁ W₀ W₁ hret₀ hret₁ horth₀
      ⟨0, hm⟩ (Matrix.single r s 1)
    change V₀ ⟨0, hm⟩ * B * W₁ ⟨0, hm⟩ = _ at h
    rw [hzero, Matrix.mul_zero, Matrix.zero_mul] at h
    have he := congrArg (fun M => M r s) h
    simp at he
  obtain ⟨a, b, hab⟩ : ∃ a b, B a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hB (Matrix.ext h)
  obtain ⟨⟨α, k⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨β, l⟩, rfl⟩ := finProdFinEquiv.surjective b
  refine ⟨r, s, α, k, β, l, ?_⟩
  simpa [B, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply,
    Finset.sum_mul, ite_and] using hab

private theorem fromBlocks_left_mem_span_mixedEndpointMPO
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hT₀ : Kraus.IsInjective T₀) (M : Matrix (Fin χ₀) (Fin χ₀) ℂ) :
    (Matrix.fromBlocks M (0 : Matrix (Fin χ₀) (Fin χ₁) ℂ) 0 0).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm ∈
        Submodule.span ℂ (Set.range (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁)) := by
  classical
  let T := mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁
  let S := Submodule.span ℂ (Set.range T)
  have hletter (i j) : T (i, j) ∈ S := Submodule.subset_span ⟨(i, j), rfl⟩
  have hM : M ∈ Submodule.span ℂ (Set.range T₀) := hT₀ ▸ Submodule.mem_top
  induction hM using Submodule.span_induction with
  | mem M hM =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hM
      obtain ⟨⟨r, s⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective j
      convert hletter (mixedEndpointPhysicalEquiv D₀ D₁ (.inl r, .inl s))
        (mixedEndpointPhysicalEquiv D₀ D₁ (.inl k, .inl l)) using 1
      ext a b
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
      cases a <;> cases b <;> simp [T, mixedEndpointMPOLetter]
  | zero => simp
  | add M N _ _ hM hN =>
      have h := S.add_mem hM hN
      change (Matrix.fromBlocks M (0 : Matrix (Fin χ₀) (Fin χ₁) ℂ) 0 0 +
        Matrix.fromBlocks N 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ∈ S at h
      simpa only [Matrix.fromBlocks_add, add_zero] using h
  | smul c M _ hM =>
      have h := S.smul_mem c hM
      change (c • Matrix.fromBlocks M (0 : Matrix (Fin χ₀) (Fin χ₁) ℂ) 0 0).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm ∈ S at h
      simpa only [Matrix.fromBlocks_smul, smul_zero] using h

private theorem fromBlocks_right_mem_span_mixedEndpointMPO
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hT₁ : Kraus.IsInjective T₁) (M : Matrix (Fin χ₁) (Fin χ₁) ℂ) :
    (Matrix.fromBlocks (0 : Matrix (Fin χ₀) (Fin χ₀) ℂ) 0 0 M).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm ∈
        Submodule.span ℂ (Set.range (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁)) := by
  classical
  let T := mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁
  let S := Submodule.span ℂ (Set.range T)
  have hletter (i j) : T (i, j) ∈ S := Submodule.subset_span ⟨(i, j), rfl⟩
  have hM : M ∈ Submodule.span ℂ (Set.range T₁) := hT₁ ▸ Submodule.mem_top
  induction hM using Submodule.span_induction with
  | mem M hM =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hM
      obtain ⟨⟨r, s⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective j
      convert hletter (mixedEndpointPhysicalEquiv D₀ D₁ (.inr r, .inr s))
        (mixedEndpointPhysicalEquiv D₀ D₁ (.inr k, .inr l)) using 1
      ext a b
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
      cases a <;> cases b <;> simp [T, mixedEndpointMPOLetter]
  | zero => simp
  | add M N _ _ hM hN =>
      have h := S.add_mem hM hN
      change (Matrix.fromBlocks (0 : Matrix (Fin χ₀) (Fin χ₀) ℂ) 0 0 M +
        Matrix.fromBlocks 0 0 0 N).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ∈ S at h
      simpa only [Matrix.fromBlocks_add, add_zero] using h
  | smul c M _ hM =>
      have h := S.smul_mem c hM
      change (c • Matrix.fromBlocks (0 : Matrix (Fin χ₀) (Fin χ₀) ℂ) 0 0 M).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm ∈ S at h
      simpa only [Matrix.fromBlocks_smul, smul_zero] using h

/-- The constructed mixed MPO is injective after three-site blocking.
The assumptions are endpoint MPO injectivity, positive state-bond
sizes and multiplicity, and the two endpoint biorthogonality identities.
No exact action reconstruction or fusion data is needed.

Source context: GLM23, `eq:orthoV` and `REsubmission.tex`, lines
1687–1689. This is the three-site conclusion from isolated endpoint data,
not the one-site claim in the source's aligned fusion setting. -/
theorem isNBlkInjective_mixedEndpointMPO_three
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hm : 0 < m)
    (hT₀ : Kraus.IsInjective T₀)
    (hT₁ : Kraus.IsInjective T₁)
    (hret₀ : ∀ μ, V₀ μ * W₀ μ = 1)
    (hret₁ : ∀ μ, V₁ μ * W₁ μ = 1)
    (horth₀ : ∀ μ ν, μ ≠ ν → V₀ μ * W₀ ν = 0)
    (horth₁ : ∀ μ ν, μ ≠ ν → V₁ μ * W₁ ν = 0) :
    Kraus.IsNBlkInjective (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁) 3 := by
  classical
  let T := mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁
  let S := Kraus.wordSpan T 1
  let e : (Fin χ₀ ⊕ Fin χ₁) ≃ Fin (χ₀ + χ₁) := finSumFinEquiv
  have hletter (i j) : T (i, j) ∈ S := by
    change T (i, j) ∈ Kraus.wordSpan T 1
    rw [Kraus.wordSpan_one]
    exact Submodule.subset_span ⟨(i, j), rfl⟩
  have hleft (M : Matrix (Fin χ₀) (Fin χ₀) ℂ) :
      (Matrix.fromBlocks M (0 : Matrix (Fin χ₀) (Fin χ₁) ℂ) 0 0).submatrix
        e.symm e.symm ∈ S := by
    change _ ∈ Kraus.wordSpan T 1
    rw [Kraus.wordSpan_one]
    exact fromBlocks_left_mem_span_mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁ hT₀ M
  have hright (M : Matrix (Fin χ₁) (Fin χ₁) ℂ) :
      (Matrix.fromBlocks (0 : Matrix (Fin χ₀) (Fin χ₀) ℂ) 0 0 M).submatrix
        e.symm e.symm ∈ S := by
    change _ ∈ Kraus.wordSpan T 1
    rw [Kraus.wordSpan_one]
    exact fromBlocks_right_mem_span_mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁ hT₁ M
  have h₀₀ (a b : Fin χ₀) : Matrix.single (e (.inl a)) (e (.inl b)) 1 ∈ S := by
    convert hleft (Matrix.single a b 1) using 1
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    cases i <;> cases j <;> simp [Matrix.single_apply, Matrix.fromBlocks]
  have h₁₁ (a b : Fin χ₁) : Matrix.single (e (.inr a)) (e (.inr b)) 1 ∈ S := by
    convert hright (Matrix.single a b 1) using 1
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    cases i <;> cases j <;> simp [Matrix.single_apply, Matrix.fromBlocks]
  have hthree {X Y Z : Matrix (Fin (χ₀ + χ₁)) (Fin (χ₀ + χ₁)) ℂ}
      (hX : X ∈ S) (hY : Y ∈ S) (hZ : Z ∈ S) :
      X * Y * Z ∈ Kraus.wordSpan T 3 := by
    change X * Y * Z ∈ Kraus.wordSpan T ((1 + 1) + 1)
    rw [Kraus.wordSpan_add, Kraus.wordSpan_add]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hX hY) hZ
  have hsandwich {C : Matrix (Fin (χ₀ + χ₁)) (Fin (χ₀ + χ₁)) ℂ}
      {a u v b : Fin (χ₀ + χ₁)} (hC : C ∈ S) (hne : C u v ≠ 0)
      (ha : Matrix.single a u 1 ∈ S) (hb : Matrix.single v b 1 ∈ S) :
      Matrix.single a b 1 ∈ Kraus.wordSpan T 3 := by
    have h := (Kraus.wordSpan T 3).smul_mem (C u v)⁻¹
      (hthree ha hC hb)
    simpa [Matrix.single_mul_mul_single, Matrix.smul_single, hne] using h
  obtain ⟨r₀, s₁, α₀, k₀, β₁, l₁, h₀₁⟩ :=
    exists_cross_entry_ne_zero V₀ V₁ W₀ W₁ hD₀ hD₁ hm hret₀ hret₁ horth₀
  obtain ⟨r₁, s₀, α₁, k₁, β₀, l₀, h₁₀⟩ :=
    exists_cross_entry_ne_zero V₁ V₀ W₁ W₀ hD₁ hD₀ hm hret₁ hret₀ horth₁
  let C₀₁ := T (mixedEndpointPhysicalEquiv D₀ D₁ (.inl r₀, .inr s₁),
      mixedEndpointPhysicalEquiv D₀ D₁ (.inl k₀, .inr l₁))
  let C₁₀ := T (mixedEndpointPhysicalEquiv D₀ D₁ (.inr r₁, .inl s₀),
      mixedEndpointPhysicalEquiv D₀ D₁ (.inr k₁, .inl l₀))
  have hC₀₁ : C₀₁ (e (.inl α₀)) (e (.inr β₁)) ≠ 0 := by
    simpa [C₀₁, T, e, mixedEndpointMPOLetter] using h₀₁
  have hC₁₀ : C₁₀ (e (.inr α₁)) (e (.inl β₀)) ≠ 0 := by
    simpa [C₁₀, T, e, mixedEndpointMPOLetter] using h₁₀
  apply Submodule.eq_top_of_forall_single_mem
  intro a b
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  cases a with
  | inl a =>
      cases b with
      | inl b => simpa using hthree (h₀₀ a b) (h₀₀ b b) (h₀₀ b b)
      | inr b => exact hsandwich (hletter _ _) hC₀₁ (h₀₀ a α₀) (h₁₁ β₁ b)
  | inr a =>
      cases b with
      | inl b => exact hsandwich (hletter _ _) hC₁₀ (h₁₁ a α₁) (h₀₀ β₀ b)
      | inr b => simpa using hthree (h₁₁ a b) (h₁₁ b b) (h₁₁ b b)

/-- The actual mixed MPO is normal, with blocking length three.
Source context: GLM23, `REsubmission.tex`, lines 1687–1689; only isolated
endpoint injectivity and biorthogonality are used here. -/
theorem isNormal_mixedEndpointMPO
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hm : 0 < m)
    (hT₀ : Kraus.IsInjective T₀)
    (hT₁ : Kraus.IsInjective T₁)
    (hret₀ : ∀ μ, V₀ μ * W₀ μ = 1)
    (hret₁ : ∀ μ, V₁ μ * W₁ μ = 1)
    (horth₀ : ∀ μ ν, μ ≠ ν → V₀ μ * W₀ ν = 0)
    (horth₁ : ∀ μ ν, μ ≠ ν → V₁ μ * W₁ ν = 0) :
    Kraus.IsNormal (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁) :=
  ⟨3, by omega, isNBlkInjective_mixedEndpointMPO_three T₀ T₁ V₀ V₁ W₀ W₁
    hD₀ hD₁ hm hT₀ hT₁ hret₀ hret₁ horth₀ horth₁⟩

/-- A positive-bond injective MPO acting exactly on a square-physical
injective MPS cannot have zero multiplicity. Square-physical injectivity
makes the MPS letters a basis, so a zero action would force every MPO
letter to vanish.

Source context: GLM23, `fusiontensors2`, `eq:orthoV`, and the physical
support restriction preceding `defAgamma`, lines 1584–1601. -/
theorem multiplicity_pos_of_injective_endpoint_action {D χ : ℕ}
    (T : MPOTensor (D * D) χ) (A : MPSTensor (D * D) D)
    (V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ)
    (W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ)
    (hχ : 0 < χ) (hT : Kraus.IsInjective T)
    (hA : Kraus.IsInjective A)
    (h : IsBiorthogonalDecomposition (MPOTensor.actTensor T A)
      (fun _ : Fin m => A) V W) : 0 < m := by
  classical
  by_contra hm
  have hm0 : m = 0 := by omega
  subst m
  have hlin : LinearIndependent ℂ A :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hA])
      (by simp [Module.finrank_matrix])
  have hzero (i j : Fin (D * D)) (α β : Fin χ) : T (i, j) α β = 0 := by
    apply Fintype.linearIndependent_iff.mp hlin (fun k => T (i, k) α β) _ j
    ext r s
    have he := congrArg (fun M => M (finProdFinEquiv (α, r))
      (finProdFinEquiv (β, s))) (h.letter i)
    simpa [MPOTensor.actTensor, Matrix.sum_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply] using he
  have hle : Submodule.span ℂ (Set.range T) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro M ⟨⟨i, j⟩, rfl⟩
    apply (Submodule.mem_bot ℂ).mpr
    ext α β
    exact hzero i j α β
  rw [hT] at hle
  have hI : (1 : Matrix (Fin χ) (Fin χ) ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hle Submodule.mem_top)
  have he := congrArg (fun M => M ⟨0, hχ⟩ ⟨0, hχ⟩) hI
  simp at he

/-- Exact endpoint actions provide the positive multiplicity and
biorthogonality needed for three-site injectivity of the mixed MPO.
One endpoint's square-physical MPS injectivity and positive MPO bond
suffice to derive positive multiplicity.

Source context: GLM23, `fusiontensors2`, `eq:orthoV`, `defAgamma`, and
`REsubmission.tex`, lines 1687–1689. The conclusion is three-site
injectivity from these endpoint data, without aligned fusion hypotheses. -/
theorem isNBlkInjective_mixedEndpointMPO_three_of_exact_action
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hχ₀ : 0 < χ₀)
    (hT₀ : Kraus.IsInjective T₀)
    (hT₁ : Kraus.IsInjective T₁) (hA₀ : Kraus.IsInjective A₀)
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ A₀)
      (fun _ : Fin m => A₀) V₀ W₀)
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ A₁)
      (fun _ : Fin m => A₁) V₁ W₁) :
    Kraus.IsNBlkInjective (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁) 3 :=
  isNBlkInjective_mixedEndpointMPO_three T₀ T₁ V₀ V₁ W₀ W₁ hD₀ hD₁
    (multiplicity_pos_of_injective_endpoint_action T₀ A₀ V₀ W₀ hχ₀ hT₀ hA₀ h₀)
    hT₀ hT₁ h₀.retract h₁.retract h₀.orthogonal h₁.orthogonal

/-! ### One-site injectivity at action multiplicity one -/

private theorem span_synthesis_slice_eq_top {D χ : ℕ}
    (T : MPOTensor (D * D) χ) (A : MPSTensor (D * D) D)
    (V : Fin 1 → Matrix (Fin D) (Fin (χ * D)) ℂ)
    (W : Fin 1 → Matrix (Fin (χ * D)) (Fin D) ℂ)
    (hT : Kraus.IsInjective T) (hA : Kraus.IsInjective A)
    (h : IsBiorthogonalDecomposition (MPOTensor.actTensor T A) (fun _ : Fin 1 => A) V W) :
    Submodule.span ℂ
      (Set.range fun p : Fin D × Fin D => fun α : Fin χ =>
        W 0 (finProdFinEquiv (α, p.1)) p.2) = ⊤ := by
  classical
  set U : Submodule ℂ (Fin χ → ℂ) := Submodule.span ℂ
    (Set.range fun p : Fin D × Fin D => fun α : Fin χ =>
      W 0 (finProdFinEquiv (α, p.1)) p.2)
  by_contra hne
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
  let c : Fin χ → ℂ := fun α => φ (Pi.single α 1)
  have hφ_eval (v : Fin χ → ℂ) : φ v = ∑ α, c α * v α := by
    have hv : v = ∑ α, v α • Pi.single α (1 : ℂ) := by
      ext α
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
  have hW_zero (k r : Fin D) : ∑ α : Fin χ, c α * W 0 (finProdFinEquiv (α, k)) r = 0 := by
    rw [← hφ_eval]
    exact hφ_ker (Submodule.subset_span ⟨(k, r), rfl⟩)
  have hlin : LinearIndependent ℂ A :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hA])
      (by simp [Module.finrank_matrix])
  have hT_zero (i j : Fin (D * D)) (β : Fin χ) : ∑ α : Fin χ, c α * T (i, j) α β = 0 := by
    apply Fintype.linearIndependent_iff.mp hlin (fun j => ∑ α : Fin χ, c α * T (i, j) α β) _ j
    ext k l
    have hact (α : Fin χ) :
        ∑ j : Fin (D * D), T (i, j) α β * A j k l =
          ∑ r : Fin D, ∑ s : Fin D,
            W 0 (finProdFinEquiv (α, k)) r * A i r s * V 0 s (finProdFinEquiv (β, l)) := by
      have he := congrArg (fun M => M (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l)))
        (h.letter i)
      rw [Finset.sum_comm]
      simpa only [MPOTensor.actTensor, Matrix.sum_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Fin.sum_univ_one, Matrix.mul_apply, Finset.sum_mul,
        Equiv.symm_apply_apply] using he
    calc
      (∑ j : Fin (D * D), (∑ α : Fin χ, c α * T (i, j) α β) • A j) k l
          = ∑ j : Fin (D * D), ∑ α : Fin χ, c α * (T (i, j) α β * A j k l) := by
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      _ = ∑ α : Fin χ, c α * (∑ j : Fin (D * D), T (i, j) α β * A j k l) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun α _ => (Finset.mul_sum ..).symm
      _ = ∑ α : Fin χ, c α * ∑ r : Fin D, ∑ s : Fin D,
            W 0 (finProdFinEquiv (α, k)) r * A i r s * V 0 s (finProdFinEquiv (β, l)) := by
            simp_rw [hact]
      _ = ∑ r : Fin D, ∑ s : Fin D,
            (∑ α : Fin χ, c α * W 0 (finProdFinEquiv (α, k)) r) *
              A i r s * V 0 s (finProdFinEquiv (β, l)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [Finset.sum_mul, mul_assoc]
      _ = 0 := by simp [hW_zero]
  have hc_zero : ∀ α₀ : Fin χ, c α₀ = 0 := by
    intro α₀
    let Ψ : Matrix (Fin χ) (Fin χ) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => ∑ α : Fin χ, c α * M α α₀
        map_add' := fun M N => by simp [Finset.sum_add_distrib, mul_add]
        map_smul' := fun r M => by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => by ring }
    have hΨ_zero : ∀ M ∈ Submodule.span ℂ (Set.range T), Ψ M = 0 := by
      intro M hM
      induction hM using Submodule.span_induction with
      | mem M hM =>
          obtain ⟨⟨i, j⟩, rfl⟩ := hM
          exact hT_zero i j α₀
      | zero => simp
      | add M N _ _ hM hN => simp [hM, hN]
      | smul r M _ hM => simp [hM]
    have hmem : Matrix.single α₀ α₀ (1 : ℂ) ∈ Submodule.span ℂ (Set.range T) := by
      rw [hT]; exact Submodule.mem_top
    have hval := hΨ_zero _ hmem
    simpa [Ψ, Matrix.single_apply] using hval
  apply hφ_ne
  ext v
  simp [hφ_eval, hc_zero]

private theorem isInjective_transpose {ι : Type*} {D : ℕ}
    {M : ι → Matrix (Fin D) (Fin D) ℂ} (hM : Submodule.span ℂ (Set.range M) = ⊤) :
    Submodule.span ℂ (Set.range fun i => (M i)ᵀ) = ⊤ := by
  let e : Matrix (Fin D) (Fin D) ℂ ≃ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    Matrix.transposeLinearEquiv (Fin D) (Fin D) ℂ ℂ
  have hmap : Submodule.map e.toLinearMap (Submodule.span ℂ (Set.range M)) = ⊤ := by
    rw [hM, Submodule.map_top, LinearEquiv.range]
  rw [Submodule.map_span, ← Set.range_comp] at hmap
  exact hmap

private theorem span_analysis_slice_eq_top {D χ : ℕ}
    (T : MPOTensor (D * D) χ) (A : MPSTensor (D * D) D)
    (V : Fin 1 → Matrix (Fin D) (Fin (χ * D)) ℂ)
    (W : Fin 1 → Matrix (Fin (χ * D)) (Fin D) ℂ)
    (hT : Kraus.IsInjective T) (hA : Kraus.IsInjective A)
    (h : IsBiorthogonalDecomposition (MPOTensor.actTensor T A) (fun _ : Fin 1 => A) V W) :
    Submodule.span ℂ
      (Set.range fun p : Fin D × Fin D => fun β : Fin χ =>
        V 0 p.1 (finProdFinEquiv (β, p.2))) = ⊤ := by
  let T' : MPOTensor (D * D) χ := fun p => (T p)ᵀ
  let A' : MPSTensor (D * D) D := fun i => (A i)ᵀ
  let V' : Fin 1 → Matrix (Fin D) (Fin (χ * D)) ℂ := fun _ => (W 0)ᵀ
  let W' : Fin 1 → Matrix (Fin (χ * D)) (Fin D) ℂ := fun _ => (V 0)ᵀ
  have h' : IsBiorthogonalDecomposition (MPOTensor.actTensor T' A') (fun _ : Fin 1 => A') V' W' :=
    { retract := fun a => by
        rw [Fin.eq_zero a]
        change (W 0)ᵀ * (V 0)ᵀ = 1
        rw [← Matrix.transpose_mul, h.retract 0, Matrix.transpose_one]
      orthogonal := fun a b hab => absurd (Subsingleton.elim a b) hab
      letter := fun i => by
        have htr : MPOTensor.actTensor T' A' i = (MPOTensor.actTensor T A i)ᵀ := by
          ext p q
          simp [MPOTensor.actTensor, Matrix.sum_apply, T', A']
        rw [htr, h.letter i]
        simp only [Fin.sum_univ_one, Matrix.transpose_mul, Matrix.mul_assoc, V', W', A'] }
  have hspan := span_synthesis_slice_eq_top T' A' V' W'
    (isInjective_transpose hT) (isInjective_transpose hA) h'
  have hrange : (Set.range fun p : Fin D × Fin D => fun β : Fin χ =>
        V 0 p.1 (finProdFinEquiv (β, p.2))) =
      Set.range fun p : Fin D × Fin D => fun α : Fin χ =>
        W' 0 (finProdFinEquiv (α, p.1)) p.2 := by
    ext v
    simp only [Set.mem_range, Prod.exists, W', Matrix.transpose_apply]
    exact ⟨fun ⟨a, b, hab⟩ => ⟨b, a, hab⟩, fun ⟨a, b, hab⟩ => ⟨b, a, hab⟩⟩
  rw [hrange]
  exact hspan

private theorem bilinear_mem_of_span_top {α β M : Type*}
    [AddCommGroup α] [Module ℂ α] [AddCommGroup β] [Module ℂ β]
    [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M}
    {U : Set α} {V : Set β} (hU : Submodule.span ℂ U = ⊤) (hV : Submodule.span ℂ V = ⊤)
    (B : α →ₗ[ℂ] β →ₗ[ℂ] M) (hgen : ∀ u ∈ U, ∀ v ∈ V, B u v ∈ S) (u : α) (v : β) :
    B u v ∈ S := by
  have hu : u ∈ Submodule.span ℂ U := hU ▸ Submodule.mem_top
  have hv : v ∈ Submodule.span ℂ V := hV ▸ Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem u hu =>
      induction hv using Submodule.span_induction with
      | mem v hv => exact hgen u hu v hv
      | zero => simp
      | add _ _ _ _ h1 h2 => simpa using S.add_mem h1 h2
      | smul _ _ _ h1 => simpa using S.smul_mem _ h1
  | zero => simp
  | add _ _ _ _ h1 h2 => simpa using S.add_mem h1 h2
  | smul _ _ _ h1 => simpa using S.smul_mem _ h1

/-- **One-site injectivity of the mixed endpoint MPO at action multiplicity one.**
When the common action multiplicity is `m = 1` and both endpoint MPOs and square-physical
endpoint MPS tensors are one-site injective with exact action decompositions, the mixed MPO
is already one-site injective without blocking. Each crossed corner is spanned by the outer
products `w_{k,r} v_{s,l}ᵀ` of synthesis and analysis slices, and endpoint injectivity forces
each vector family to span its bond space.

Source: `docs/paper-gaps/glm23_mixed_operator_one_site_injectivity.tex`, paragraph
"Multiplicity one", analyzing Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5,
lines 1687–1689. -/
theorem isInjective_mixedEndpointMPO_of_multiplicity_one
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (V₀ : Fin 1 → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin 1 → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin 1 → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin 1 → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hT₀ : Kraus.IsInjective T₀) (hT₁ : Kraus.IsInjective T₁)
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁)
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ A₀) (fun _ : Fin 1 => A₀) V₀ W₀)
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ A₁) (fun _ : Fin 1 => A₁) V₁ W₁) :
    Kraus.IsInjective (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁) := by
  classical
  let T := mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁
  let S : Submodule ℂ (Matrix (Fin (χ₀ + χ₁)) (Fin (χ₀ + χ₁)) ℂ) := Submodule.span ℂ (Set.range T)
  let e : (Fin χ₀ ⊕ Fin χ₁) ≃ Fin (χ₀ + χ₁) := finSumFinEquiv
  have hletter (i j) : T (i, j) ∈ S := Submodule.subset_span ⟨(i, j), rfl⟩
  have hleft (M : Matrix (Fin χ₀) (Fin χ₀) ℂ) :
      (Matrix.fromBlocks M (0 : Matrix (Fin χ₀) (Fin χ₁) ℂ) 0 0).submatrix e.symm e.symm ∈ S :=
    fromBlocks_left_mem_span_mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁ hT₀ M
  have hright (M : Matrix (Fin χ₁) (Fin χ₁) ℂ) :
      (Matrix.fromBlocks (0 : Matrix (Fin χ₀) (Fin χ₀) ℂ) 0 0 M).submatrix e.symm e.symm ∈ S :=
    fromBlocks_right_mem_span_mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁ hT₁ M
  have hW₀ := span_synthesis_slice_eq_top T₀ A₀ V₀ W₀ hT₀ hA₀ h₀
  have hV₁ := span_analysis_slice_eq_top T₁ A₁ V₁ W₁ hT₁ hA₁ h₁
  have hW₁ := span_synthesis_slice_eq_top T₁ A₁ V₁ W₁ hT₁ hA₁ h₁
  have hV₀ := span_analysis_slice_eq_top T₀ A₀ V₀ W₀ hT₀ hA₀ h₀
  let B01 : (Fin χ₀ → ℂ) →ₗ[ℂ] (Fin χ₁ → ℂ) →ₗ[ℂ] Matrix (Fin (χ₀ + χ₁)) (Fin (χ₀ + χ₁)) ℂ :=
    LinearMap.mk₂ ℂ
      (fun u v => (Matrix.fromBlocks (0 : Matrix (Fin χ₀) (Fin χ₀) ℂ)
        (Matrix.vecMulVec u v) 0 0).submatrix e.symm e.symm)
      (fun u₁ u₂ v => by
        ext i j; simp only [Matrix.submatrix_apply, Matrix.add_apply]
        cases e.symm i <;> cases e.symm j <;> simp [Matrix.add_vecMulVec])
      (fun c u v => by
        ext i j; simp only [Matrix.submatrix_apply, Matrix.smul_apply]
        cases e.symm i <;> cases e.symm j <;> simp [Matrix.smul_vecMulVec])
      (fun u v₁ v₂ => by
        ext i j; simp only [Matrix.submatrix_apply, Matrix.add_apply]
        cases e.symm i <;> cases e.symm j <;> simp [Matrix.vecMulVec_add])
      (fun c u v => by
        ext i j; simp only [Matrix.submatrix_apply, Matrix.smul_apply]
        cases e.symm i <;> cases e.symm j <;> simp [Matrix.vecMulVec_smul])
  let B10 : (Fin χ₁ → ℂ) →ₗ[ℂ] (Fin χ₀ → ℂ) →ₗ[ℂ] Matrix (Fin (χ₀ + χ₁)) (Fin (χ₀ + χ₁)) ℂ :=
    LinearMap.mk₂ ℂ
      (fun u v => (Matrix.fromBlocks (0 : Matrix (Fin χ₀) (Fin χ₀) ℂ) 0
        (Matrix.vecMulVec u v) 0).submatrix e.symm e.symm)
      (fun u₁ u₂ v => by
        ext i j; simp only [Matrix.submatrix_apply, Matrix.add_apply]
        cases e.symm i <;> cases e.symm j <;> simp [Matrix.add_vecMulVec])
      (fun c u v => by
        ext i j; simp only [Matrix.submatrix_apply, Matrix.smul_apply]
        cases e.symm i <;> cases e.symm j <;> simp [Matrix.smul_vecMulVec])
      (fun u v₁ v₂ => by
        ext i j; simp only [Matrix.submatrix_apply, Matrix.add_apply]
        cases e.symm i <;> cases e.symm j <;> simp [Matrix.vecMulVec_add])
      (fun c u v => by
        ext i j; simp only [Matrix.submatrix_apply, Matrix.smul_apply]
        cases e.symm i <;> cases e.symm j <;> simp [Matrix.vecMulVec_smul])
  have hcross01 (u : Fin χ₀ → ℂ) (v : Fin χ₁ → ℂ) : B01 u v ∈ S := by
    refine bilinear_mem_of_span_top hW₀ hV₁ B01 ?_ u v
    rintro _ ⟨⟨k, r⟩, rfl⟩ _ ⟨⟨s, l⟩, rfl⟩
    convert hletter (mixedEndpointPhysicalEquiv D₀ D₁ (.inl r, .inr s))
      (mixedEndpointPhysicalEquiv D₀ D₁ (.inl k, .inr l)) using 1
    ext a b
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    cases a <;> cases b <;>
      simp [T, B01, e, mixedEndpointMPOLetter, Matrix.vecMulVec_apply]
  have hcross10 (u : Fin χ₁ → ℂ) (v : Fin χ₀ → ℂ) : B10 u v ∈ S := by
    refine bilinear_mem_of_span_top hW₁ hV₀ B10 ?_ u v
    rintro _ ⟨⟨k, r⟩, rfl⟩ _ ⟨⟨s, l⟩, rfl⟩
    convert hletter (mixedEndpointPhysicalEquiv D₀ D₁ (.inr r, .inl s))
      (mixedEndpointPhysicalEquiv D₀ D₁ (.inr k, .inl l)) using 1
    ext a b
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    cases a <;> cases b <;>
      simp [T, B10, e, mixedEndpointMPOLetter, Matrix.vecMulVec_apply]
  apply Submodule.eq_top_of_forall_single_mem
  intro a b
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  cases a with
  | inl a =>
      cases b with
      | inl b =>
          convert hleft (Matrix.single a b 1) using 1
          ext i j
          obtain ⟨i, rfl⟩ := e.surjective i
          obtain ⟨j, rfl⟩ := e.surjective j
          cases i <;> cases j <;> simp [Matrix.single_apply, Matrix.fromBlocks]
      | inr b =>
          convert hcross01 (Pi.single a 1) (Pi.single b 1) using 1
          ext i j
          obtain ⟨i, rfl⟩ := e.surjective i
          obtain ⟨j, rfl⟩ := e.surjective j
          cases i with
          | inl i =>
              cases j with
              | inl j => simp [B01, Matrix.fromBlocks]
              | inr j =>
                  by_cases hi : a = i <;> by_cases hj : b = j <;>
                    simp [B01, Matrix.fromBlocks, Matrix.vecMulVec_apply, hi, hj, eq_comm]
          | inr i =>
              cases j <;> simp [B01, Matrix.fromBlocks]
  | inr a =>
      cases b with
      | inl b =>
          convert hcross10 (Pi.single a 1) (Pi.single b 1) using 1
          ext i j
          obtain ⟨i, rfl⟩ := e.surjective i
          obtain ⟨j, rfl⟩ := e.surjective j
          cases i with
          | inl i =>
              cases j <;> simp [B10, Matrix.fromBlocks]
          | inr i =>
              cases j with
              | inl j =>
                  by_cases hi : a = i <;> by_cases hj : b = j <;>
                    simp [B10, Matrix.fromBlocks, Matrix.vecMulVec_apply, hi, hj, eq_comm]
              | inr j => simp [B10, Matrix.fromBlocks]
      | inr b =>
          convert hright (Matrix.single a b 1) using 1
          ext i j
          obtain ⟨i, rfl⟩ := e.surjective i
          obtain ⟨j, rfl⟩ := e.surjective j
          cases i <;> cases j <;> simp [Matrix.single_apply, Matrix.fromBlocks]

/-- Equivalent `IsNBlkInjective … 1` phrasing of one-site injectivity of the mixed endpoint
MPO at action multiplicity one.

Source: `docs/paper-gaps/glm23_mixed_operator_one_site_injectivity.tex`, paragraph
"Multiplicity one". -/
theorem isNBlkInjective_mixedEndpointMPO_one_of_exact_action
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (V₀ : Fin 1 → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin 1 → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin 1 → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin 1 → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hT₀ : Kraus.IsInjective T₀) (hT₁ : Kraus.IsInjective T₁)
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁)
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ A₀) (fun _ : Fin 1 => A₀) V₀ W₀)
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ A₁) (fun _ : Fin 1 => A₁) V₁ W₁) :
    Kraus.IsNBlkInjective (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁) 1 :=
  Kraus.isNBlkInjective_one_of_isInjective
    (isInjective_mixedEndpointMPO_of_multiplicity_one T₀ T₁ A₀ A₁ V₀ V₁ W₀ W₁
      hT₀ hT₁ hA₀ hA₁ h₀ h₁)

/-- **Group-indexed MPO families with single-copy actions.** For two group-indexed MPO
families (`MPOTensor.GroupFamily`) of one-site injective operator tensors acting on one-site
injective square-physical endpoint states with single-copy (`Fin 1`) exact actions, the mixed
endpoint operator at every index `g` is one-site injective.

Source: `docs/paper-gaps/glm23_mixed_operator_one_site_injectivity.tex`, paragraph
"Multiplicity one". -/
theorem isInjective_mixedEndpointMPO_groupFamily {G : Type*}
    (F₀ : MPOTensor.GroupFamily G (Fin (D₀ * D₀)))
    (F₁ : MPOTensor.GroupFamily G (Fin (D₁ * D₁)))
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (V₀ : ∀ g : G, Matrix (Fin D₀) (Fin (F₀.bondDim g * D₀)) ℂ)
    (V₁ : ∀ g : G, Matrix (Fin D₁) (Fin (F₁.bondDim g * D₁)) ℂ)
    (W₀ : ∀ g : G, Matrix (Fin (F₀.bondDim g * D₀)) (Fin D₀) ℂ)
    (W₁ : ∀ g : G, Matrix (Fin (F₁.bondDim g * D₁)) (Fin D₁) ℂ)
    (hF₀ : ∀ g : G, Kraus.IsInjective (F₀.tensor g))
    (hF₁ : ∀ g : G, Kraus.IsInjective (F₁.tensor g))
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ g : G, IsBiorthogonalDecomposition (MPOTensor.actTensor (F₀.tensor g) A₀)
      (fun _ : Fin 1 => A₀) (fun _ => V₀ g) (fun _ => W₀ g))
    (h₁ : ∀ g : G, IsBiorthogonalDecomposition (MPOTensor.actTensor (F₁.tensor g) A₁)
      (fun _ : Fin 1 => A₁) (fun _ => V₁ g) (fun _ => W₁ g))
    (g : G) :
    Kraus.IsInjective (mixedEndpointMPO (F₀.tensor g) (F₁.tensor g)
      (fun _ : Fin 1 => V₀ g) (fun _ : Fin 1 => V₁ g)
      (fun _ : Fin 1 => W₀ g) (fun _ : Fin 1 => W₁ g)) :=
  isInjective_mixedEndpointMPO_of_multiplicity_one (F₀.tensor g) (F₁.tensor g) A₀ A₁
    (fun _ => V₀ g) (fun _ => V₁ g) (fun _ => W₀ g) (fun _ => W₁ g)
    (hF₀ g) (hF₁ g) hA₀ hA₁ (h₀ g) (h₁ g)

/-! ### Exact dimension obstruction for one-site simultaneous spanning -/

section OneSiteObstruction

/-- Whenever the total off-diagonal bond dimension `∑ a, χ₀ a * χ₁ a` exceeds
the number `D₀ ^ 2 * D₁ ^ 2` of `(inl, inr)` physical letters, simultaneous
one-site spanning of `mixedEndpointMPO` is impossible (for any dependent
multiplicities `m : Fin r → ℕ`). Source: GLM23, Section 5;
`docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`. -/
theorem not_wordTupleSpanTop_one_mixedEndpointMPO_of_lt {r D₀ D₁ : ℕ}
    {χ₀ χ₁ m : Fin r → ℕ}
    (T₀ : ∀ a : Fin r, MPOTensor (D₀ * D₀) (χ₀ a))
    (T₁ : ∀ a : Fin r, MPOTensor (D₁ * D₁) (χ₁ a))
    (VA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (VA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (WA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hlt : D₀ ^ 2 * D₁ ^ 2 < ∑ a : Fin r, χ₀ a * χ₁ a) :
    ¬ MPSTensor.WordTupleSpanTop
      (fun a ↦ mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) 1 := by
  classical
  intro hSpan
  let M : ∀ a : Fin r, MPOTensor ((D₀ + D₁) * (D₀ + D₁)) (χ₀ a + χ₁ a) :=
    fun a ↦ mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
  let V := ∀ a : Fin r, Matrix (Fin (χ₀ a)) (Fin (χ₁ a)) ℂ
  let π : (∀ a : Fin r, Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ) →ₗ[ℂ] V :=
    { toFun := fun X a α β ↦ X a (finSumFinEquiv (.inl α)) (finSumFinEquiv (.inr β))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ (X) (a : Fin r) (α : Fin (χ₀ a)) (β : Fin (χ₁ a)) :
      π X a α β = X a (finSumFinEquiv (.inl α)) (finSumFinEquiv (.inr β)) := rfl
  have hπ_surj : Function.Surjective π := fun Y ↦
    ⟨fun a ↦ (Matrix.fromBlocks (0 : Matrix (Fin (χ₀ a)) (Fin (χ₀ a)) ℂ) (Y a)
        (0 : Matrix (Fin (χ₁ a)) (Fin (χ₀ a)) ℂ) 0).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm,
      funext fun a ↦ Matrix.ext fun α β ↦ by simp [hπ]⟩
  let P := Fin D₀ × Fin D₁ × Fin D₀ × Fin D₁
  let g : P → V := fun ⟨r₀, s₁, k₀, l₁⟩ ↦
    π (fun a ↦ M a (mixedEndpointPhysicalEquiv D₀ D₁ (.inl r₀, .inr s₁),
      mixedEndpointPhysicalEquiv D₀ D₁ (.inl k₀, .inr l₁)))
  have hspan_g : Submodule.span ℂ (Set.range g) = ⊤ := by
    have htop : Submodule.map π (Submodule.span ℂ (Set.range (MPSTensor.wordTuple M 1))) = ⊤ := by
      rw [hSpan, Submodule.map_top, LinearMap.range_eq_top.2 hπ_surj]
    rw [Submodule.map_span] at htop
    refine top_unique ?_
    rw [← htop, Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    obtain ⟨⟨r', s⟩, hr⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective (w 0).fst
    obtain ⟨⟨k, l⟩, hk⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective (w 0).snd
    have hw : π (MPSTensor.wordTuple M 1 w) =
        π (fun a ↦ M a (mixedEndpointPhysicalEquiv D₀ D₁ (r', s),
          mixedEndpointPhysicalEquiv D₀ D₁ (k, l))) := by
      funext a; ext α β
      simp [hπ, MPSTensor.wordTuple, List.ofFn_succ, hr, hk]
    rw [hw]
    have hz_mem {x : V} (hx : ∀ a α β, x a α β = 0) : x ∈ Submodule.span ℂ (Set.range g) := by
      rw [show x = 0 from funext fun a ↦ Matrix.ext fun α β ↦ hx a α β]
      exact Submodule.zero_mem _
    rcases r' with r₀ | r₁ <;> rcases s with s₀ | s₁ <;>
      rcases k with k₀ | k₁ <;> rcases l with l₀ | l₁
    all_goals first
      | exact Submodule.subset_span ⟨(r₀, s₁, k₀, l₁), rfl⟩
      | exact hz_mem fun a α β ↦ by simp [hπ, M, mixedEndpointMPOLetter]
  have hsurj : Function.Surjective (Fintype.linearCombination ℂ g) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan_g]
  have hle : Module.finrank ℂ V ≤ Module.finrank ℂ (P → ℂ) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  have hfinV : Module.finrank ℂ V = ∑ a : Fin r, χ₀ a * χ₁ a := by
    simp [V, Module.finrank_pi_fintype, Module.finrank_matrix]
  have hfinP : Module.finrank ℂ (P → ℂ) = D₀ ^ 2 * D₁ ^ 2 := by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_univ, P, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hfinV, hfinP] at hle
  omega

/-- Concrete two-block obstruction (`r = 2`, `D₀ = D₁ = 1`, `χ₀ = χ₁ = 1`, `m = 1`):
simultaneous one-site spanning of `mixedEndpointMPO` fails because `1 < 2`. -/
theorem not_wordTupleSpanTop_one_mixedEndpointMPO_two_blocks
    (T₀ : ∀ _ : Fin 2, MPOTensor (1 * 1) 1)
    (T₁ : ∀ _ : Fin 2, MPOTensor (1 * 1) 1)
    (VA₀ : ∀ _ : Fin 2, Fin 1 → Matrix (Fin 1) (Fin (1 * 1)) ℂ)
    (VA₁ : ∀ _ : Fin 2, Fin 1 → Matrix (Fin 1) (Fin (1 * 1)) ℂ)
    (WA₀ : ∀ _ : Fin 2, Fin 1 → Matrix (Fin (1 * 1)) (Fin 1) ℂ)
    (WA₁ : ∀ _ : Fin 2, Fin 1 → Matrix (Fin (1 * 1)) (Fin 1) ℂ) :
    ¬ MPSTensor.WordTupleSpanTop
      (fun a ↦ mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) 1 :=
  not_wordTupleSpanTop_one_mixedEndpointMPO_of_lt T₀ T₁ VA₀ VA₁ WA₀ WA₁ (by decide)

end OneSiteObstruction

end MPSTensor.MPOSymmetry
