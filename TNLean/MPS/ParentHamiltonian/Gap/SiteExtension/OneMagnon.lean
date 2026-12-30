/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Blocking
public import QICLean.ManyBody.Sites.OneMagnon

/-!
# Isometric splitting of a single excitation

A logical excitation can be distributed over its block with any
normalized complex amplitudes. These maps preserve the vacuum.
Changing the amplitudes at fixed total weight on each block needs
only one layer of disjoint unitaries. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SpinChain

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem singleDown_ne_zero (v : V) : singleDown v ≠ 0 := by
  intro h
  simpa [singleDown] using congrFun h v

theorem oneMagnon_zero_config (a : V → ℂ) : oneMagnon a 0 = 0 :=
  oneMagnon_eq_zero_of_not_singleDown a fun i ↦ (singleDown_ne_zero i).symm

/-- Sum against a one-magnon vector by restricting to its support. -/
theorem dotProduct_oneMagnon (g : (V → Fin 2) → ℂ) (a : V → ℂ) :
    g ⬝ᵥ oneMagnon a = ∑ i, g (singleDown i) * a i := by
  simp only [dotProduct, oneMagnon, Finset.mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp

/-- Vacuum and a one-magnon vector as the two columns of a local encoding. -/
def magnonColumns (a : V → ℂ) : Matrix (V → Fin 2) (Fin 2) ℂ :=
  Matrix.of fun σ i ↦ if i = 0 then (if σ = 0 then 1 else 0) else oneMagnon a σ

theorem magnonColumns_gram (a : V → ℂ) :
    (magnonColumns a)ᴴ * magnonColumns a =
      diagonal (fun i : Fin 2 ↦ if i = 0 then 1 else ((∑ v, ‖a v‖ ^ 2 : ℝ) : ℂ)) := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  fin_cases i <;> fin_cases j
  · simp [magnonColumns]
  · simp [magnonColumns, oneMagnon_zero_config]
  · simp [magnonColumns, oneMagnon_zero_config]
  · change (fun σ ↦ star (oneMagnon a σ)) ⬝ᵥ oneMagnon a = _
    rw [dotProduct_oneMagnon]
    simp only [oneMagnon_singleDown, Fin.isValue, Fin.reduceFinMk, ↓reduceIte, one_ne_zero,
      Complex.ofReal_sum, Complex.ofReal_pow]
    exact sum_congr rfl fun i _ ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]

theorem magnonColumns_isIsometry {a : V → ℂ} (h : ∑ v, ‖a v‖ ^ 2 = 1) :
    (magnonColumns a).IsIsometry := by
  change (magnonColumns a)ᴴ * magnonColumns a = 1
  rw [magnonColumns_gram, h]
  simp [diagonal_one]

end SpinChain

namespace ManyBody

open SpinChain

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Encode at a block using the restriction of a common profile to
the sites of that block. -/
def blockMagnonColumns (f : V → W) (a : V → ℂ) (i : W) :
    Matrix (blockSystem f (fun _ ↦ Fin 2) i) (Fin 2) ℂ :=
  magnonColumns fun v ↦ a v.val

omit [Fintype W] in
theorem blockMagnonColumns_gram (f : V → W) (a : V → ℂ) (i : W) :
    (blockMagnonColumns f a i)ᴴ * blockMagnonColumns f a i =
      diagonal (fun j : Fin 2 ↦ if j = 0 then 1 else
        ((∑ v ∈ blockPreimage f {i}, ‖a v‖ ^ 2 : ℝ) : ℂ)) := by
  unfold blockMagnonColumns
  rw [magnonColumns_gram, sum_coe_sort _ (fun v ↦ ‖a v‖ ^ 2)]

omit [Fintype W] in
private theorem singleDown_block_iff (f : V → W)
    (σ : Config (blockSystem f (fun _ ↦ Fin 2))) (i : W)
    (v : ↥(blockPreimage f {i})) :
    blockConfigEquiv f (fun _ ↦ Fin 2) σ = singleDown v.val ↔
      σ i = singleDown v ∧ ∀ j, j ≠ i → σ j = 0 := by
  have hv := (mem_blockPreimage_singleton f).mp v.property
  constructor
  · intro h
    have hx (j : W) (x : ↥(blockPreimage f {j})) :
        σ j x = singleDown v.val x.val := by
      rw [← blockConfigEquiv_apply_of_eq f σ ((mem_blockPreimage_singleton f).mp x.property)]
      rw [h]
    constructor
    · funext x
      rw [hx]
      simp [singleDown]
    · intro j hj
      funext x
      have hn : x.val ≠ v.val := by
        intro he
        exact hj (((mem_blockPreimage_singleton f).mp x.property).symm.trans
          ((congrArg f he).trans hv))
      rw [hx]
      simp [singleDown, hn]
  · rintro ⟨hi, h⟩
    funext x
    by_cases hx : f x = i
    · rw [blockConfigEquiv_apply_of_eq f σ hx, hi]
      simp only [singleDown, Subtype.ext_iff]
    · have hn : x ≠ v.val := fun he ↦ hx ((congrArg f he).trans hv)
      rw [blockConfigEquiv_apply, h _ hx]
      simp [singleDown, hn]

private theorem blockMagnonColumns_single (f : V → W) (a : V → ℂ)
    (σ : Config (blockSystem f (fun _ ↦ Fin 2))) (i : W) :
    piKronecker (blockMagnonColumns f a) σ (singleDown i) =
      ∑ v ∈ blockPreimage f {i},
        if blockConfigEquiv f (fun _ ↦ Fin 2) σ = singleDown v then a v else 0 := by
  rw [piKronecker_apply, ← sum_coe_sort]
  simp only [singleDown_block_iff]
  by_cases h : ∀ j, j ≠ i → σ j = 0
  · rw [prod_eq_single i]
    · simp only [and_iff_left h]
      simp [blockMagnonColumns, magnonColumns, singleDown, oneMagnon]
    · intro j _ hj
      simp [blockMagnonColumns, magnonColumns, singleDown, hj, h j hj]
    · simp
  · obtain ⟨j, hj, hn⟩ : ∃ j, j ≠ i ∧ σ j ≠ 0 := by simpa using h
    rw [prod_eq_zero (mem_univ j)]
    · simp [h]
    · simp [blockMagnonColumns, magnonColumns, singleDown, hj, hn]

/-- **Composition of one-magnon encodings.** A coarse amplitude `z i`
is multiplied by the fine amplitude `a v` on every site in block `i`. -/
theorem piKronecker_blockMagnonColumns_mulVec (f : V → W) (a : V → ℂ) (z : W → ℂ) :
    piKronecker (blockMagnonColumns f a) *ᵥ oneMagnon z =
      oneMagnon (fun v ↦ a v * z (f v)) ∘ blockConfigEquiv f (fun _ ↦ Fin 2) := by
  funext σ
  rw [mulVec, dotProduct_oneMagnon, Function.comp_apply, oneMagnon, ← sum_fiberwise _ f]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [blockMagnonColumns_single, Finset.sum_mul]
  simp only [blockPreimage, mem_singleton]
  refine sum_congr rfl fun v hv ↦ ?_
  rw [(mem_filter.mp hv).2, ite_mul, zero_mul]

namespace Interaction.RealizesGap

variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {S : ι → Finset W}
  {E Δ : ℝ} {a b : V → ℂ} {z : W → ℂ}

/-- Split one excitation per logical site with arbitrary normalized
profiles, retaining the gap and the termwise strength. -/
theorem exists_split_magnon {Φ : Interaction (fun _ : W ↦ Fin 2) S}
    (h : Φ.RealizesGap (oneMagnon z) E Δ) (hΔ : 0 < Δ) (f : V → W)
    (ha : ∀ i, ∑ v ∈ blockPreimage f {i}, ‖a v‖ ^ 2 = 1) :
    ∃ Ψ : Interaction (fun _ : V ↦ Fin 2) (fun t ↦ blockPreimage f (S t)),
      Ψ.RealizesGap (oneMagnon fun v ↦ a v * z (f v)) E Δ := by
  have hu (i) : (blockMagnonColumns f a i).IsIsometry := by
    apply magnonColumns_isIsometry
    rw [sum_coe_sort _ (fun v ↦ ‖a v‖ ^ 2), ha]
  have hx := h.extendSites hΔ hu (fun _ _ ↦ by simp)
  rw [piKronecker_blockMagnonColumns_mulVec] at hx
  exact ⟨_, ofBlocks f (X := fun _ ↦ Fin 2) hx⟩

omit [Fintype W] in
/-- Redistribute amplitude inside disjoint blocks. Equal total local
mass on each block suffices, even when some blocks are empty. -/
theorem exists_redistribute_magnon [Finite W] {Φ : Interaction (fun _ : V ↦ Fin 2) T}
    (h : Φ.RealizesGap (oneMagnon a) E Δ) (hΔ : 0 < Δ) (f : V → W)
    (he : ∀ i, ∑ v ∈ blockPreimage f {i}, ‖b v‖ ^ 2 =
      ∑ v ∈ blockPreimage f {i}, ‖a v‖ ^ 2) :
    ∃ Ψ : Interaction (fun _ : V ↦ Fin 2) (fun t ↦ blockPreimage f ((T t).image f)),
      Ψ.RealizesGap (oneMagnon b) E Δ := by
  let := Fintype.ofFinite W
  refine h.exists_of_block_gram hΔ f (blockMagnonColumns f a) (blockMagnonColumns f b)
    (fun i ↦ ?_) (oneMagnon fun _ ↦ 1) ?_ ?_
  · rw [blockMagnonColumns_gram, blockMagnonColumns_gram, he]
  · simpa only [mul_one] using piKronecker_blockMagnonColumns_mulVec f a (fun _ ↦ 1)
  · simpa only [mul_one] using piKronecker_blockMagnonColumns_mulVec f b (fun _ ↦ 1)

end Interaction.RealizesGap

end ManyBody
