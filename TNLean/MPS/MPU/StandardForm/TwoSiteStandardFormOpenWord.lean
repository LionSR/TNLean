/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardForm
import QICLean.Analysis.Isometry.UnitaryKronecker
import QICLean.Algebra.Combinatorics.FinSumPermutation
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# Open words and local observables in a two-site standard form

The two half factors of a supplied two-site standard form expose the virtual
ends of a finite word. At three complete blocks, the two internal half-factor
contractions form the shifted gates. Unitarity of the supplied gates then
intertwines an arbitrary middle input observable with an observable on the
four neighboring output half-sites. The virtual indices remain free in the
main identity. Separate consequences allow arbitrary virtual endpoint
matrices and complete-block words on either side.

This assumes supplied standard-form data, not that the tensor itself is an
MPU. It does not assert stabilization of finite-chain conjugations or
construct a QCA.

## References

* arXiv:1703.09188, equations `uuvv` and `StandardForm`, lines 532--543 and
  603--622.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker
open Matrix

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}

/-- The left exposed half factor of one source-standard-form letter.
Source: arXiv:1703.09188, equation `StandardForm`, lines 603--617. -/
noncomputable def twoSiteLeftHalf
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (i : Fin 2 → α) :
    Matrix (Fin D) (Fin ℓ) ℂ :=
  fun a t => S.X₂ (a, i 0) t

/-- The right exposed half factor of one source-standard-form letter.
Source: arXiv:1703.09188, equation `StandardForm`, lines 603--617. -/
noncomputable def twoSiteRightHalf
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (i : Fin 2 → α) :
    Matrix (Fin r) (Fin D) ℂ :=
  fun s c => S.X₁ (i 1, c) s

/-- The unshifted gate with its physical input pair fixed.
Source: arXiv:1703.09188, equation `uuvv`, lines 532--543. -/
noncomputable def twoSiteInputGate
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) (j : Fin 2 → α) :
    Matrix (Fin ℓ) (Fin r) ℂ :=
  fun t s => u (t, s) (j 0, j 1)

/-- The shifted gate with its neighboring physical output pair fixed.
Source: arXiv:1703.09188, equation `uuvv`, lines 532--543. -/
noncomputable def twoSiteOutputLink
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (i i' : Fin 2 → α) : Matrix (Fin r) (Fin ℓ) ℂ :=
  fun s t => v (i 1, i' 0) (s, t)

/-- A source-standard-form letter factors through its two open half factors
and the unshifted gate. Source: arXiv:1703.09188, equation `StandardForm`,
lines 603--617. -/
theorem twoSite_letter_factorization
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (i j : Fin 2 → α) :
    W (i, j) = twoSiteLeftHalf S i * twoSiteInputGate u j * twoSiteRightHalf S i := by
  ext a c
  simp only [S.W_apply, Matrix.mul_apply, twoSiteLeftHalf, twoSiteInputGate,
    twoSiteRightHalf]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Adjacent half factors contract to the shifted gate without closing the
virtual ends. Source: arXiv:1703.09188, equation `vdagger`, lines 532--543. -/
theorem twoSite_adjacent_halves
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (i i' : Fin 2 → α) :
    twoSiteRightHalf S i * twoSiteLeftHalf S i' = twoSiteOutputLink v i i' := by
  ext s t
  simp only [Matrix.mul_apply, twoSiteRightHalf, twoSiteLeftHalf,
    twoSiteOutputLink]
  rw [S.v_apply]

/-- The gate product from the first unshifted gate to the open right virtual
end. The list contains all later complete two-site blocks. -/
noncomputable def twoSiteOpenGateTail
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (i j : Fin 2 → α) :
    List ((Fin 2 → α) × (Fin 2 → α)) → Matrix (Fin ℓ) (Fin D) ℂ
  | [] => twoSiteInputGate u j * twoSiteRightHalf S i
  | (i', j') :: rest =>
      twoSiteInputGate u j * twoSiteOutputLink v i i' *
        twoSiteOpenGateTail S i' j' rest

/-- Open-word factorization of the supplied standard form. No virtual trace
or cyclic end contraction occurs; the first left half and last right half
remain available for arbitrary residual boundary factors. -/
theorem twoSite_evalWord_open_gate_factorization
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (i j : Fin 2 → α)
    (rest : List ((Fin 2 → α) × (Fin 2 → α))) :
    evalWord W (i :: rest.map Prod.fst) (j :: rest.map Prod.snd) =
      twoSiteLeftHalf S i * twoSiteOpenGateTail S i j rest := by
  induction rest generalizing i j with
  | nil =>
      simp [evalWord_cons, evalWord_nil, twoSiteOpenGateTail,
        twoSite_letter_factorization S, Matrix.mul_assoc]
  | cons hd tl ih =>
      cases hd with
      | mk i' j' =>
          simp only [List.map_cons, twoSiteOpenGateTail]
          rw [evalWord_cons, ih i' j', twoSite_letter_factorization S i j]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (twoSiteRightHalf S i)
            (twoSiteLeftHalf S i') (twoSiteOpenGateTail S i' j' tl)]
          rw [twoSite_adjacent_halves S i i']

/-- Arbitrary virtual endpoint factors do not alter any internal gate
contraction. In the mixed-block application they are the residual prefix and
suffix products, respectively. -/
theorem twoSite_trace_open_gate_with_endpoints
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (P Q : Matrix (Fin D) (Fin D) ℂ)
    (i j : Fin 2 → α)
    (rest : List ((Fin 2 → α) × (Fin 2 → α))) :
    Matrix.trace (P * evalWord W (i :: rest.map Prod.fst) (j :: rest.map Prod.snd) * Q) =
      Matrix.trace (P * twoSiteLeftHalf S i * twoSiteOpenGateTail S i j rest * Q) := by
  rw [twoSite_evalWord_open_gate_factorization S i j]
  simp only [Matrix.mul_assoc]

private theorem unitaryBetween_mul_pullThrough
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (U : Matrix ι κ ℂ) (hU : U.IsUnitaryBetween)
    (A : Matrix κ κ ℂ) :
    U * A = (U * A * Uᴴ) * U := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hU.1]
  simp

/-- Extend the complete middle matrix by the identity on its exterior
link factors, in the source order `(r, ℓ, r, ℓ)`.
Source: arXiv:1703.09188, StandardForm/SF, lines 603–622. -/
noncomputable def twoLinkMiddleLift
    (C : Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ) :
    Matrix ((Fin r × Fin ℓ) × (Fin r × Fin ℓ))
      ((Fin r × Fin ℓ) × (Fin r × Fin ℓ)) ℂ :=
  fun x y =>
    (1 : Matrix (Fin r) (Fin r) ℂ) x.1.1 y.1.1 *
      C (x.1.2, x.2.1) (y.1.2, y.2.1) *
        (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) x.2.2 y.2.2

private noncomputable def twoLinkBoundaryInput
    (L : Fin r → ℂ) (R : Fin ℓ → ℂ)
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) :
    Matrix ((Fin r × Fin ℓ) × (Fin r × Fin ℓ)) (α × α) ℂ :=
  fun x j => L x.1.1 * u (x.1.2, x.2.1) j * R x.2.2

omit [Fintype α] [DecidableEq α] in
private theorem twoLinkMiddleLift_mul_boundaryInput_apply
    (L : Fin r → ℂ) (R : Fin ℓ → ℂ)
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (C : Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ)
    (x : (Fin r × Fin ℓ) × (Fin r × Fin ℓ))
    (j : α × α) :
    (twoLinkMiddleLift C * twoLinkBoundaryInput L R u) x j =
      L x.1.1 * (C * u) (x.1.2, x.2.1) j * R x.2.2 := by
  simp only [Matrix.mul_apply, twoLinkMiddleLift, twoLinkBoundaryInput,
    Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
    zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr₂ fun x₁ _ x₂ _ ↦ ?_
  ring

private theorem twoLink_boundaryInput_pullThrough
    (L : Fin r → ℂ) (R : Fin ℓ → ℂ)
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (hu : u.IsUnitaryBetween)
    (A : Matrix (α × α) (α × α) ℂ) :
    twoLinkBoundaryInput L R u * A =
      twoLinkMiddleLift (u * A * uᴴ) * twoLinkBoundaryInput L R u := by
  ext x j
  rw [twoLinkMiddleLift_mul_boundaryInput_apply]
  rw [← unitaryBetween_mul_pullThrough u hu A]
  simp only [Matrix.mul_apply, twoLinkBoundaryInput]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Two neighbouring copies of the gate `v`. -/
noncomputable def twoLinkOutputGate
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) :
    Matrix ((α × α) × (α × α))
      ((Fin r × Fin ℓ) × (Fin r × Fin ℓ)) ℂ :=
  v ⊗ₖ v

/-- The observable on two neighboring shifted output pairs induced by an
observable on the intervening unshifted input pair. In the link order
`(r, ℓ, r, ℓ)`, it is
`(v ⊗ v) (1_r ⊗ (u A uᴴ) ⊗ 1_ℓ) (v ⊗ v)ᴴ`.

Source context: arXiv:1703.09188, equations `uuvv` and `StandardForm`, lines
532--543 and 603--622. -/
noncomputable def twoLinkOutputObservable
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (A : Matrix (α × α) (α × α) ℂ) :
    Matrix ((α × α) × (α × α))
      ((α × α) × (α × α)) ℂ :=
  twoLinkOutputGate v * twoLinkMiddleLift (u * A * uᴴ) *
    (twoLinkOutputGate v)ᴴ

omit [DecidableEq α] in
/-- The actual four-half-site output is the full matrix-unit expansion of
its two shifted gate factors. The same shifted gate occurs on both
neighbouring pairs, with the middle coordinates ordered left then right.
Source: CPSV17, StandardForm, lines 603--622; Schumacher--Werner,
bruleU/bruleV and locMarg, lines 980--1008. -/
theorem twoLinkOutputObservable_eq_sum_kronecker
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (A : Matrix (α × α) (α × α) ℂ) :
    twoLinkOutputObservable u v A =
      ∑ i : Fin ℓ × Fin r, ∑ j : Fin ℓ × Fin r, (u * A * uᴴ) i j •
        ((v * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ
            Matrix.single i.1 j.1 (1 : ℂ)) * vᴴ) ⊗ₖ
          (v * (Matrix.single i.2 j.2 (1 : ℂ) ⊗ₖ
            (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ)) * vᴴ)) := by
  classical
  let F : Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ →ₗ[ℂ]
      Matrix ((Fin r × Fin ℓ) × (Fin r × Fin ℓ))
        ((Fin r × Fin ℓ) × (Fin r × Fin ℓ)) ℂ :=
    { toFun := twoLinkMiddleLift
      map_add' := by
        intro B C
        ext x y
        simp only [twoLinkMiddleLift, Matrix.add_apply]
        ring
      map_smul' := by
        intro c B
        ext x y
        simp only [twoLinkMiddleLift, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hsingle (i j : Fin ℓ × Fin r) (c : ℂ) :
      F (Matrix.single i j c) = c •
        (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Matrix.single i.1 j.1 (1 : ℂ)) ⊗ₖ
          (Matrix.single i.2 j.2 (1 : ℂ) ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ))) := by
    ext ⟨⟨x₁, x₂⟩, x₃, x₄⟩ ⟨⟨y₁, y₂⟩, y₃, y₄⟩
    obtain ⟨i₁, i₂⟩ := i
    obtain ⟨j₁, j₂⟩ := j
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, twoLinkMiddleLift,
      Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      Matrix.single_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hmiddle (C : Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ) :
      twoLinkMiddleLift C =
        ∑ i : Fin ℓ × Fin r, ∑ j : Fin ℓ × Fin r, C i j •
          (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Matrix.single i.1 j.1 (1 : ℂ)) ⊗ₖ
            (Matrix.single i.2 j.2 (1 : ℂ) ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ))) := by
    change F C = _
    conv_lhs => rw [Matrix.matrix_eq_sum_single C]
    simp only [map_sum, hsingle]
  rw [twoLinkOutputObservable, hmiddle]
  simp only [twoLinkOutputGate, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]

/-- The local middle-site pull-through is an operator identity for every
choice of the two exposed boundary coefficients. -/
private theorem twoLink_open_middle_intertwiner
    (L : Fin r → ℂ) (R : Fin ℓ → ℂ)
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (A : Matrix (α × α) (α × α) ℂ) :
    (twoLinkOutputGate v * twoLinkBoundaryInput L R u) * A =
      twoLinkOutputObservable u v A *
        (twoLinkOutputGate v * twoLinkBoundaryInput L R u) := by
  let V := twoLinkOutputGate v
  let C := twoLinkMiddleLift (u * A * uᴴ)
  have hV : V.IsUnitaryBetween := by
    dsimp [V, twoLinkOutputGate]
    exact hv.kronecker v v hv
  change (V * twoLinkBoundaryInput L R u) * A =
    (V * C * Vᴴ) * (V * twoLinkBoundaryInput L R u)
  calc
    (V * twoLinkBoundaryInput L R u) * A =
        V * (twoLinkBoundaryInput L R u * A) := by rw [Matrix.mul_assoc]
    _ = V * (C * twoLinkBoundaryInput L R u) := by
      rw [twoLink_boundaryInput_pullThrough L R u hu A]
    _ = (V * C) * twoLinkBoundaryInput L R u := by rw [Matrix.mul_assoc]
    _ = ((V * C * Vᴴ) * V) * twoLinkBoundaryInput L R u := by
      exact congrArg (fun X => X * twoLinkBoundaryInput L R u)
        (unitaryBetween_mul_pullThrough V hV C)
    _ = (V * C * Vᴴ) * (V * twoLinkBoundaryInput L R u) := by
      rw [Matrix.mul_assoc]

private noncomputable def twoLinkOutputSlice
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (a : α × α) : Matrix (Fin r) (Fin ℓ) ℂ :=
  fun s t => v a (s, t)

private noncomputable def twoLinkInputSlice
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (j : α × α) : Matrix (Fin ℓ) (Fin r) ℂ :=
  fun t s => u (t, s) j

omit [Fintype α] [DecidableEq α] in
private theorem twoLink_open_coefficient
    (P : Matrix (Fin D) (Fin r) ℂ)
    (Q : Matrix (Fin ℓ) (Fin D) ℂ)
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (a b : α × α) (j : α × α)
    (c e : Fin D) :
    (P * twoLinkOutputSlice v a * twoLinkInputSlice u j *
        twoLinkOutputSlice v b * Q) c e =
      (twoLinkOutputGate v *
        twoLinkBoundaryInput (fun s => P c s) (fun t => Q t e) u)
          (a, b) j := by
  simp only [Matrix.mul_apply, twoLinkOutputSlice,
    twoLinkInputSlice, twoLinkOutputGate,
    Matrix.kronecker_apply, twoLinkBoundaryInput, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  rw [Fintype.sum_last_first_four]
  apply Finset.sum_congr₂
  intro s₀ _ t₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr₂
  intro s₁ _ t₂ _
  ring

/-- The exact three-block open-word coefficient has two internal output
links. The first and last complete blocks contribute arbitrary boundary
coefficients, while the virtual indices `c` and `e` remain uncontracted. -/
private theorem twoSite_threeBlock_open_coefficient
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (i₀ i₁ i₂ j₀ j₁ j₂ : Fin 2 → α) (c e : Fin D) :
    (evalWord W [i₀, i₁, i₂] [j₀, j₁, j₂]) c e =
      (twoLinkOutputGate v *
        twoLinkBoundaryInput
          (fun s => (twoSiteLeftHalf S i₀ * twoSiteInputGate u j₀) c s)
          (fun t => (twoSiteInputGate u j₂ * twoSiteRightHalf S i₂) t e) u)
        ((i₀ 1, i₁ 0), (i₁ 1, i₂ 0))
        (j₁ 0, j₁ 1) := by
  have hfac := twoSite_evalWord_open_gate_factorization S i₀ j₀
    [(i₁, j₁), (i₂, j₂)]
  simp only [List.map_cons, List.map_nil, twoSiteOpenGateTail] at hfac
  rw [hfac]
  have hcoeff := twoLink_open_coefficient
    (twoSiteLeftHalf S i₀ * twoSiteInputGate u j₀)
    (twoSiteInputGate u j₂ * twoSiteRightHalf S i₂)
    u v
    (i₀ 1, i₁ 0)
    (i₁ 1, i₂ 0)
    (j₁ 0, j₁ 1) c e
  have hs₀ : twoLinkOutputSlice v (i₀ 1, i₁ 0) = twoSiteOutputLink v i₀ i₁ := rfl
  have hs₁ : twoLinkOutputSlice v (i₁ 1, i₂ 0) = twoSiteOutputLink v i₁ i₂ := rfl
  have hu₁ : twoLinkInputSlice u (j₁ 0, j₁ 1) = twoSiteInputGate u j₁ := rfl
  simpa only [Matrix.mul_assoc, hs₀, hs₁, hu₁] using hcoeff

private noncomputable def twoSiteLeftEdge
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (e : α) :
    Matrix (Fin D) (Fin ℓ) ℂ :=
  fun c t => S.X₂ (c, e) t

private noncomputable def twoSiteRightEdge
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (e : α) :
    Matrix (Fin r) (Fin D) ℂ :=
  fun s c => S.X₁ (e, c) s

/-- The open three-letter source word, regarded as a matrix from the middle
input pair to the two neighboring output pairs. The exterior output
half-sites, exterior input pairs, and virtual indices are fixed but arbitrary.

Source context: arXiv:1703.09188, equation `StandardForm`, lines 603--617. -/
noncomputable def twoSiteThreeBlockOpen
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (_S : TwoSiteStandardFormData W u v)
    (eL eR : α) (j₀ j₂ : Fin 2 → α)
    (c e : Fin D) :
    Matrix ((α × α) × (α × α)) (α × α) ℂ :=
  fun x j₁ =>
    (evalWord W
      [(finTwoArrowEquiv α).symm (eL, x.1.1),
        (finTwoArrowEquiv α).symm (x.1.2, x.2.1),
        (finTwoArrowEquiv α).symm (x.2.2, eR)]
      [j₀, (finTwoArrowEquiv α).symm j₁, j₂]) c e

private theorem twoSiteThreeBlockOpen_eq
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (eL eR : α) (j₀ j₂ : Fin 2 → α)
    (c e : Fin D) :
    twoSiteThreeBlockOpen S eL eR j₀ j₂ c e =
      twoLinkOutputGate v *
        twoLinkBoundaryInput
          (fun s => (twoSiteLeftEdge S eL * twoSiteInputGate u j₀) c s)
          (fun t => (twoSiteInputGate u j₂ * twoSiteRightEdge S eR) t e) u := by
  ext x j₁
  rcases x with ⟨⟨a₀, a₁⟩, ⟨b₀, b₁⟩⟩
  have hL : twoSiteLeftHalf S ![eL, a₀] = twoSiteLeftEdge S eL := by
    ext a t
    simp [twoSiteLeftHalf, twoSiteLeftEdge]
  have hR : twoSiteRightHalf S ![b₁, eR] = twoSiteRightEdge S eR := by
    ext s a
    simp [twoSiteRightHalf, twoSiteRightEdge]
  simpa only [twoSiteThreeBlockOpen, finTwoArrowEquiv_symm_apply, hL, hR,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.eta] using
    (twoSite_threeBlock_open_coefficient S
      ((finTwoArrowEquiv α).symm (eL, a₀))
      ((finTwoArrowEquiv α).symm (a₁, b₀))
      ((finTwoArrowEquiv α).symm (b₁, eR))
      j₀ ((finTwoArrowEquiv α).symm j₁) j₂ c e)

/-- Three complete source blocks intertwine a middle input observable with
an observable on the two neighboring output links, while the first and last
virtual indices and the two exterior output coordinates remain free.

This is an open-word consequence of arXiv:1703.09188, equations `uuvv` and
`StandardForm`, lines 532--543 and 603--622; it does not use a virtual trace. -/
theorem twoSite_threeBlock_open_intertwiner
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (eL eR : α) (j₀ j₂ : Fin 2 → α)
    (c e : Fin D) (A : Matrix (α × α) (α × α) ℂ) :
    twoSiteThreeBlockOpen S eL eR j₀ j₂ c e * A =
      twoLinkOutputObservable u v A *
        twoSiteThreeBlockOpen S eL eR j₀ j₂ c e := by
  rw [twoSiteThreeBlockOpen_eq]
  exact twoLink_open_middle_intertwiner _ _ u v S.u_unitary S.v_unitary A

private theorem twoSite_threeBlock_weighted_intertwiner
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (eL eR : α) (j₀ j₂ : Fin 2 → α)
    (coeff : Fin D → Fin D → ℂ)
    (A : Matrix (α × α) (α × α) ℂ) :
    (∑ e, ∑ c, coeff c e • twoSiteThreeBlockOpen S eL eR j₀ j₂ c e) * A =
      twoLinkOutputObservable u v A *
        (∑ e, ∑ c, coeff c e • twoSiteThreeBlockOpen S eL eR j₀ j₂ c e) := by
  calc
    (∑ e, ∑ c, coeff c e • twoSiteThreeBlockOpen S eL eR j₀ j₂ c e) * A =
        ∑ e, ∑ c, coeff c e • (twoSiteThreeBlockOpen S eL eR j₀ j₂ c e * A) := by
      simp only [Matrix.sum_mul, Matrix.smul_mul]
    _ = ∑ e, ∑ c, coeff c e •
        (twoLinkOutputObservable u v A *
          twoSiteThreeBlockOpen S eL eR j₀ j₂ c e) := by
      simp_rw [twoSite_threeBlock_open_intertwiner S eL eR j₀ j₂]
    _ = twoLinkOutputObservable u v A *
        (∑ e, ∑ c, coeff c e • twoSiteThreeBlockOpen S eL eR j₀ j₂ c e) := by
      simp only [Matrix.mul_sum, Matrix.mul_smul]

/-- The three-block coefficient with arbitrary matrices at both virtual ends.
Its row and column spaces are the same as for `twoSiteThreeBlockOpen`.
Source context: arXiv:1703.09188, lines 603--622. -/
noncomputable def twoSiteThreeBlockTrace
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (_S : TwoSiteStandardFormData W u v)
    (P Q : Matrix (Fin D) (Fin D) ℂ)
    (eL eR : α) (j₀ j₂ : Fin 2 → α) :
    Matrix ((α × α) × (α × α)) (α × α) ℂ :=
  fun x j₁ =>
    Matrix.trace (P *
      evalWord W
        [(finTwoArrowEquiv α).symm (eL, x.1.1),
          (finTwoArrowEquiv α).symm (x.1.2, x.2.1),
          (finTwoArrowEquiv α).symm (x.2.2, eR)]
        [j₀, (finTwoArrowEquiv α).symm j₁, j₂] * Q)

private theorem twoSiteThreeBlockTrace_eq_weighted
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (P Q : Matrix (Fin D) (Fin D) ℂ)
    (eL eR : α) (j₀ j₂ : Fin 2 → α) :
    twoSiteThreeBlockTrace S P Q eL eR j₀ j₂ =
      ∑ e, ∑ c, (Q * P) e c • twoSiteThreeBlockOpen S eL eR j₀ j₂ c e := by
  ext x j₁
  simp only [twoSiteThreeBlockTrace]
  rw [Matrix.trace_mul_cycle]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    twoSiteThreeBlockOpen, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Arbitrary virtual prefix and suffix matrices can be contracted after the
three-block operator identity without changing its support on the two
neighboring output links. This is a consequence of the open identity, not a
replacement for it. Source context: arXiv:1703.09188, lines 603--622. -/
theorem twoSite_threeBlock_trace_intertwiner_with_endpoints
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (P Q : Matrix (Fin D) (Fin D) ℂ)
    (eL eR : α) (j₀ j₂ : Fin 2 → α)
    (A : Matrix (α × α) (α × α) ℂ) :
    twoSiteThreeBlockTrace S P Q eL eR j₀ j₂ * A =
      twoLinkOutputObservable u v A *
        twoSiteThreeBlockTrace S P Q eL eR j₀ j₂ := by
  rw [twoSiteThreeBlockTrace_eq_weighted]
  exact twoSite_threeBlock_weighted_intertwiner S eL eR j₀ j₂
    (fun c e => (Q * P) e c) A

/-- The three-block coefficient after arbitrary complete-block prefix and
suffix words have been attached and the virtual trace taken. The prefix and
suffix words remain explicit. Source context: arXiv:1703.09188, lines
603--622. -/
noncomputable def twoSiteBufferedTrace
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (_S : TwoSiteStandardFormData W u v)
    (preI preJ sufI sufJ : List (Fin 2 → α))
    (eL eR : α) (j₀ j₂ : Fin 2 → α) :
    Matrix ((α × α) × (α × α)) (α × α) ℂ :=
  fun x j₁ =>
    Matrix.trace (evalWord W
      (preI ++ ([(finTwoArrowEquiv α).symm (eL, x.1.1),
        (finTwoArrowEquiv α).symm (x.1.2, x.2.1),
        (finTwoArrowEquiv α).symm (x.2.2, eR)] ++ sufI))
      (preJ ++ ([j₀, (finTwoArrowEquiv α).symm j₁, j₂] ++ sufJ)))

private theorem twoSiteBufferedTrace_eq
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (preI preJ sufI sufJ : List (Fin 2 → α))
    (hpre : preI.length = preJ.length)
    (eL eR : α) (j₀ j₂ : Fin 2 → α) :
    twoSiteBufferedTrace S preI preJ sufI sufJ eL eR j₀ j₂ =
      twoSiteThreeBlockTrace S
        (evalWord W preI preJ) (evalWord W sufI sufJ) eL eR j₀ j₂ := by
  ext x j₁
  simp only [twoSiteBufferedTrace, twoSiteThreeBlockTrace]
  rw [evalWord_append W preI preJ _ _ hpre]
  rw [evalWord_append W
    [(finTwoArrowEquiv α).symm (eL, x.1.1),
      (finTwoArrowEquiv α).symm (x.1.2, x.2.1),
      (finTwoArrowEquiv α).symm (x.2.2, eR)]
    [j₀, (finTwoArrowEquiv α).symm j₁, j₂] sufI sufJ (by simp)]
  rw [Matrix.mul_assoc]

/-- The same local output observable intertwines the three-block word even
after arbitrary complete-block words are attached on both sides. Physical
residual sites enter through the more general virtual-endpoint identity.
Source context: arXiv:1703.09188, lines 603--622. -/
theorem twoSite_threeBlock_buffered_intertwiner
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (preI preJ sufI sufJ : List (Fin 2 → α))
    (hpre : preI.length = preJ.length)
    (eL eR : α) (j₀ j₂ : Fin 2 → α)
    (A : Matrix (α × α) (α × α) ℂ) :
    twoSiteBufferedTrace S preI preJ sufI sufJ eL eR j₀ j₂ * A =
      twoLinkOutputObservable u v A *
        twoSiteBufferedTrace S preI preJ sufI sufJ eL eR j₀ j₂ := by
  rw [twoSiteBufferedTrace_eq S preI preJ sufI sufJ hpre]
  exact twoSite_threeBlock_trace_intertwiner_with_endpoints S _ _ eL eR j₀ j₂ A

end MPOTensor
