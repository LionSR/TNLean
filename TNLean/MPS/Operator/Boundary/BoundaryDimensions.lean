/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.Word
public import TNLean.MPS.Tensor
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Fixed boundary spaces for nonempty words

Keep every matrix entry of every nonempty product. An input can be identified
with zero precisely when every letter kills it. On the output side the required
space is the sum of the letter images. The two dimensions can be different.
These are dimensions for arbitrary linear boundary vectors, with the input
encoding or output embedding fixed over all words.

This elementary calculation is used for the stacked Fibonacci example.

## References

* For the motivating distinction between periodic and open products see
  Bultinck et al., arXiv:1511.08090, §3.2. The dimension calculation is elementary.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Module LinearMap

namespace MPTensor

variable {α ι : Type*} [Fintype ι] (M : MPTensor α ι)

/-- Directions of the right boundary invisible to every letter. -/
def inputKernel : Submodule ℂ (ι → ℂ) := ⨅ h, ker (M h).mulVecLin

/-- Smallest fixed output subspace containing every letter image. -/
def outputSpace : Submodule ℂ (ι → ℂ) := ⨆ h, range (M h).mulVecLin

/-- Dimension of the right boundary after quotienting out invisible inputs. -/
def inputDim : ℕ := finrank ℂ ((ι → ℂ) ⧸ inputKernel M)

/-- Dimension of the sum of the letter images. -/
def outputDim : ℕ := finrank ℂ (outputSpace M)

theorem mem_inputKernel (x : ι → ℂ) :
    x ∈ inputKernel M ↔ ∀ h, M h *ᵥ x = 0 := by
  simp only [inputKernel, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Any fixed linear input map which retains the letter actions must have
at least the quotient dimension. -/
theorem inputDim_le [FiniteDimensional ℂ V] (J : (ι → ℂ) →ₗ[ℂ] V)
    (h : ker J ≤ inputKernel M) : inputDim M ≤ finrank ℂ V := by
  have hr := J.finrank_range_add_finrank_ker
  have hq := (inputKernel M).finrank_quotient_add_finrank
  have hm := Submodule.finrank_mono h
  have hd := (range J).finrank_le
  unfold inputDim
  omega

/-- Dual lower bound for any fixed output map. -/
theorem outputDim_le [FiniteDimensional ℂ V] (L : V →ₗ[ℂ] (ι → ℂ))
    (h : outputSpace M ≤ range L) : outputDim M ≤ finrank ℂ V :=
  (Submodule.finrank_mono h).trans L.finrank_range_le

/-- A family of tests recoverable from the letters lower-bounds the input dimension. -/
theorem rank_le_inputDim {κ : Type*} (S : Matrix κ ι ℂ)
    (h : inputKernel M ≤ ker S.mulVecLin) : S.rank ≤ inputDim M := by
  have hr := S.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at hr
  have hq := (inputKernel M).finrank_quotient_add_finrank
  have hm := Submodule.finrank_mono h
  unfold inputDim
  omega

variable [DecidableEq ι]

/-- A linear code is sufficient for all nonempty words iff it loses only
directions killed by every letter. The decoder need not be assumed linear. -/
theorem input_iff (J : (ι → ℂ) →ₗ[ℂ] V) :
    (∀ (w : List α) (h : α) (x y : ι → ℂ), J x = J y →
      Kraus.evalWord M (w ++ [h]) *ᵥ x = Kraus.evalWord M (w ++ [h]) *ᵥ y) ↔
    ker J ≤ inputKernel M := by
  constructor
  · intro H x hx
    rw [mem_inputKernel]
    intro h
    simpa using H [] h x 0 (by simpa using hx)
  · intro H w h x y he
    have hk : x - y ∈ ker J := by simp [he]
    have hz := (mem_inputKernel M _).mp (H hk) h
    rw [Matrix.mulVec_sub, sub_eq_zero] at hz
    simp only [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hz]

/-- The optimal quotient admits linear decoders for every nonempty word. -/
theorem input_factor (w : List α) (h : α) :
    ∃ D : ((ι → ℂ) ⧸ inputKernel M) →ₗ[ℂ] (ι → ℂ),
      (Kraus.evalWord M (w ++ [h])).mulVecLin = D ∘ₗ (inputKernel M).mkQ := by
  let A := (Kraus.evalWord M (w ++ [h])).mulVecLin
  have hk : inputKernel M ≤ ker A := by
    intro x hx
    have hz := (mem_inputKernel M _).mp hx h
    simp [A, Kraus.evalWord_append, hz]
  exact ⟨(inputKernel M).liftQ A hk, rfl⟩

/-- The output space attains the lower bound for all nonempty words. -/
theorem output_factor (h : α) (w : List α) :
    ∃ D : (ι → ℂ) →ₗ[ℂ] outputSpace M,
      (Kraus.evalWord M (h :: w)).mulVecLin = (outputSpace M).subtype ∘ₗ D := by
  rw [Kraus.evalWord_cons, Matrix.mulVecLin_mul]
  let A := (M h).mulVecLin ∘ₗ (Kraus.evalWord M w).mulVecLin
  have ha : range A ≤ outputSpace M :=
    (LinearMap.range_comp_le_range _ _).trans (le_iSup (fun j ↦ range (M j).mulVecLin) h)
  exact ⟨A.codRestrict _ (fun x ↦ ha (mem_range_self _ x)), rfl⟩

/-- Requiring the empty word in addition forces the full input dimension. -/
theorem full_input_of_empty [FiniteDimensional ℂ V] (J : (ι → ℂ) →ₗ[ℂ] V)
    (h : ∀ x y, J x = J y → Kraus.evalWord M [] *ᵥ x = Kraus.evalWord M [] *ᵥ y) :
    Fintype.card ι ≤ finrank ℂ V := by
  have hj : Function.Injective J := fun x y e ↦ by simpa using h x y e
  simpa using LinearMap.finrank_le_finrank_of_injective hj

end MPTensor
