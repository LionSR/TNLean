/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Compression.ExplicitGauge

/-!
# Split compression data from fusion tensors

A tensor `B` splits onto a finite family of blocks `C s` when there are fusion tensors
`V_s`, `W_s` with `W_s V_t = δ_{st}` and `B^i = ∑_s V_s C_s^i W_s`. These two identities
determine a multi-block compression of `B` onto the family with vanishing remainder: the
common kernel of the `W_s` has dimension `z = D_B - ∑_s D_s`, and any basis of it completes
the columns of the `V_s` to a basis of the bond space, in which every `B^i` is block diagonal
with the blocks `C_s^i` and `z` zeros.

## Main definitions

* `MPSTensor.MultiBlockCompression.ofFusionTensors`: the compression datum of a pair of
  biorthogonal families of fusion tensors.
* `MPSTensor.MultiBlockCompression.ofRingFusionTensors`: the same from identities over a ring
  `R` embedded in the complex numbers, up to a common denominator `c`:
  `W_s V_t = c δ_{st}` and `c B^i = ∑_s V_s C_s^i W_s`.

## Main results

* `MPSTensor.MultiBlockCompression.left_ofFusionTensors`,
  `MPSTensor.MultiBlockCompression.right_ofFusionTensors`: the compression pair of a slot is
  the given pair `W_s`, `V_s`.
* `MPSTensor.MultiBlockCompression.remainder_ofFusionTensors`: the remainder vanishes.
* `MPSTensor.MultiBlockCompression.mul_right_eq_right_mul`,
  `MPSTensor.MultiBlockCompression.left_mul_eq_mul_left`: the compression pairs of a
  datum with vanishing remainder intertwine the letters site by site.
-/

@[expose] public section

open scoped Matrix

namespace MPSTensor

variable {α : Type*} {DB : ℕ} {ι : Type*} [DecidableEq ι] {D : ι → ℕ} {S : Finset ι} {z : ℕ}

/-- The biorthogonality relations `W_s V_t = c δ_{st}` of two families of fusion tensors, with
a common scalar `c`. -/
abbrev IsBiorthogonal {R : Type*} [CommRing R] (S : Finset ι)
    (V : ∀ s, Matrix (Fin DB) (Fin (D s)) R) (W : ∀ s, Matrix (Fin (D s)) (Fin DB) R)
    (c : R) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S,
    W s * V t = Matrix.of fun (i : Fin (D s)) (j : Fin (D t)) =>
      if s = t ∧ (i : ℕ) = j then c else 0

/-! ### Completing fusion tensors to a gauge -/

section Gauge

variable {V : ∀ s, Matrix (Fin DB) (Fin (D s)) ℂ} {W : ∀ s, Matrix (Fin (D s)) (Fin DB) ℂ}

/-- Biorthogonal fusion tensors extend to a change of bond coordinates whose rows on the slot
`s` are those of `W_s` and whose inverse has there the columns of `V_s`. A basis of the common
kernel of the `W_s` supplies the zero slots. -/
theorem exists_gauge_of_isBiorthogonal (hz : DB = ∑ s ∈ S, D s + z)
    (hWV : IsBiorthogonal S V W 1) :
    ∃ g : (Fin DB → ℂ) ≃ₗ[ℂ] (BlockSpace D S z → ℂ), ∀ s : {s // s ∈ S},
      Matrix.blockProj (slotSize D) (Sum.inl s) * gaugeMatrix g = W s.val ∧
        gaugeMatrixInv g * Matrix.blockEmbed (slotSize D) (Sum.inl s) = V s.val := by
  classical
  let Q := (s : {s // s ∈ S}) × Fin (D s.val)
  let P : Matrix Q (Fin DB) ℂ := Matrix.of fun x y => W x.1.val x.2 y
  let R : Matrix (Fin DB) Q ℂ := Matrix.of fun y x => V x.1.val y x.2
  have hPR : P * R = 1 := by
    ext ⟨s, i⟩ ⟨t, j⟩
    refine (congrFun (congrFun (hWV s.val s.property t.val t.property) i) j).trans ?_
    rw [Matrix.of_apply, Matrix.one_apply]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · obtain ⟨s, hs⟩ := s
      obtain ⟨t, ht⟩ := t
      obtain ⟨h₁, h₂⟩ := h
      dsimp only at h₁
      subst h₁
      exact congrArg _ (Fin.ext h₂)
    · cases h
      exact ⟨rfl, rfl⟩
  let K := LinearMap.ker P.mulVecLin
  have hK : Module.finrank ℂ K = Module.finrank ℂ (Fin z → ℂ) := by
    have hsurj : Function.Surjective P.mulVecLin := fun u =>
      ⟨R *ᵥ u, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPR, Matrix.one_mulVec]⟩
    have h := P.mulVecLin.finrank_range_add_finrank_ker
    have hQ : Fintype.card Q = ∑ s ∈ S, D s := by
      simpa [Q] using Finset.sum_attach S D
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hQ] at h
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    change _ + Module.finrank ℂ K = DB at h
    omega
  let b : K ≃ₗ[ℂ] (Fin z → ℂ) := LinearEquiv.ofFinrankEq _ _ hK
  have hmem : ∀ v, v - R *ᵥ (P *ᵥ v) ∈ K := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPR,
      Matrix.one_mulVec, sub_self]
  let k : (Fin DB → ℂ) →ₗ[ℂ] K :=
    (LinearMap.id - R.mulVecLin ∘ₗ P.mulVecLin).codRestrict K hmem
  have hk : ∀ v, (k v : Fin DB → ℂ) = v - R *ᵥ (P *ᵥ v) := fun _ => rfl
  let toF : (Fin DB → ℂ) →ₗ[ℂ] (BlockSpace D S z → ℂ) := LinearMap.pi fun x =>
    match x with
    | ⟨Sum.inl s, i⟩ => LinearMap.proj (⟨s, i⟩ : Q) ∘ₗ P.mulVecLin
    | ⟨Sum.inr t, _⟩ => LinearMap.proj t ∘ₗ (b : K →ₗ[ℂ] (Fin z → ℂ)) ∘ₗ k
  have hinj : Function.Injective toF := (injective_iff_map_eq_zero toF).mpr fun v hv => by
    have hP : P *ᵥ v = 0 := funext fun x => congrFun hv ⟨Sum.inl x.1, x.2⟩
    have hkv : k v = 0 := b.injective (by
      rw [map_zero]; exact funext fun t => congrFun hv ⟨Sum.inr t, (0 : Fin 1)⟩)
    simpa [hP] using (hk v).symm.trans (congrArg Subtype.val hkv)
  let g := toF.linearEquivOfInjective hinj (by
    simpa [Finset.sum_attach S D] using hz)
  have hg : ∀ v, g v = toF v := fun _ => rfl
  refine ⟨g, fun s => ?_⟩
  have hV : gaugeMatrix g * V s.val = Matrix.blockEmbed (slotSize D) (Sum.inl s) := by
    ext x j
    have hcol : (V s.val).col j = R *ᵥ Pi.single ⟨s, j⟩ 1 := by
      rw [Matrix.mulVec_single_one]; rfl
    have hx : (gaugeMatrix g * V s.val) x j = toF (R *ᵥ Pi.single ⟨s, j⟩ 1) x := by
      rw [← hg, ← gaugeMatrix_mulVec, ← hcol]; rfl
    rw [hx]
    rcases x with ⟨t | t, i⟩
    · change (P *ᵥ (R *ᵥ Pi.single ⟨s, j⟩ 1)) ⟨t, i⟩ = _
      rw [Matrix.mulVec_mulVec, hPR, Matrix.one_mulVec]
      by_cases h : (⟨t, i⟩ : Q) = ⟨s, j⟩
      · cases h
        rw [Pi.single_eq_same, Matrix.blockEmbed_apply_fst_eq]
        simp
      · rw [Pi.single_eq_of_ne h, Matrix.blockEmbed_apply_of_ne]
        intro h'
        cases h'
        exact h rfl
    · have hks : k (R *ᵥ Pi.single ⟨s, j⟩ 1) = 0 := Subtype.ext (by
        rw [hk, Matrix.mulVec_mulVec _ P R, hPR, Matrix.one_mulVec, sub_self]; rfl)
      change b (k _) t = _
      rw [hks, map_zero, Matrix.blockEmbed_apply_of_fst_ne (by simp)]
      rfl
  refine ⟨?_, ?_⟩
  · ext i y
    have h := congrFun (gaugeMatrix_mulVec g (Pi.single y 1)) ⟨Sum.inl s, i⟩
    rw [Matrix.mulVec_single_one, hg] at h
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨Sum.inl s, i⟩ : BlockSpace D S z)]
    · refine (by simp [Matrix.blockProj, Matrix.blockEmbed] :
        _ = gaugeMatrix g ⟨Sum.inl s, i⟩ y).trans (h.trans ?_)
      change (P *ᵥ Pi.single y 1) ⟨s, i⟩ = _
      rw [Matrix.mulVec_single_one]
      rfl
    · intro x _ hx
      rw [Matrix.blockProj, Matrix.transpose_apply, Matrix.blockEmbed_apply_of_ne hx, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [← hV, ← Matrix.mul_assoc, gaugeMatrixInv_mul_gaugeMatrix, Matrix.one_mul]

end Gauge

/-! ### The compression datum -/

namespace MultiBlockCompression

variable {B : MPTensor α (Fin DB)} {C : ∀ s, MPTensor α (Fin (D s))}

/-- A compression with vanishing remainder reconstructs `B` from its blocks (P5 note,
`eq:p5-main-reconstruction` with `R = 0`). -/
theorem eq_sum_right_mul_mul_left (P : MultiBlockCompression B S C) (hP : P.remainder = 0)
    (i : α) :
    B i = ∑ s : {s // s ∈ S}, P.right s * C s.val i * P.left s := by
  have h : B i - ∑ s : {s // s ∈ S}, P.right s * C s.val i * P.left s = 0 := congrFun hP i
  exact sub_eq_zero.mp h

/-- **The sitewise right intertwiner of a split compression**: `B^i V_s = V_s C_s^i`. -/
theorem mul_right_eq_right_mul (P : MultiBlockCompression B S C) (hP : P.remainder = 0)
    (i : α) (t : {s // s ∈ S}) :
    B i * P.right t = P.right t * C t.val i := by
  rw [P.eq_sum_right_mul_mul_left hP i, Matrix.sum_mul, Finset.sum_eq_single t]
  · rw [Matrix.mul_assoc, P.left_mul_right_self, Matrix.mul_one]
  · intro s _ hst
    rw [Matrix.mul_assoc, P.left_mul_right_of_ne hst, Matrix.mul_zero]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- **The sitewise left intertwiner of a split compression**: `W_s B^i = C_s^i W_s`. -/
theorem left_mul_eq_mul_left (P : MultiBlockCompression B S C) (hP : P.remainder = 0)
    (i : α) (t : {s // s ∈ S}) :
    P.left t * B i = C t.val i * P.left t := by
  rw [P.eq_sum_right_mul_mul_left hP i, Matrix.mul_sum, Finset.sum_eq_single t]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.left_mul_right_self, Matrix.one_mul]
  · intro s _ hst
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.left_mul_right_of_ne (Ne.symm hst),
      Matrix.zero_mul, Matrix.zero_mul]
  · intro h
    exact absurd (Finset.mem_univ t) h

section Complex

variable {V : ∀ s, Matrix (Fin DB) (Fin (D s)) ℂ} {W : ∀ s, Matrix (Fin (D s)) (Fin DB) ℂ}

/-- In the completed coordinates a sum `∑_s V_s X_s W_s` is block diagonal, with the blocks
`X_s` on the target slots and zero on the zero slots. -/
private theorem conjMatrix_sum_fusionTensors {g : (Fin DB → ℂ) ≃ₗ[ℂ] (BlockSpace D S z → ℂ)}
    (hg : ∀ s : {s // s ∈ S},
      Matrix.blockProj (slotSize D) (Sum.inl s) * gaugeMatrix g = W s.val ∧
        gaugeMatrixInv g * Matrix.blockEmbed (slotSize D) (Sum.inl s) = V s.val) (i : α) :
    conjMatrix g (∑ s ∈ S, V s * C s i * W s) =
      Matrix.blockDiagonal' (blockOf D C i : ∀ _ : BlockIndex S z, _) := by
  rw [← Matrix.sum_blockEmbed_mul_mul_blockProj, Fintype.sum_sum_type]
  simp only [blockOf, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_attach, conjMatrix_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← (hg s).1, ← (hg s).2, conjMatrix_eq_gaugeMatrix_mul]
  simp only [Matrix.mul_assoc]
  rw [gaugeMatrix_mul_gaugeMatrixInv, Matrix.mul_one, ← Matrix.mul_assoc (gaugeMatrix g),
    gaugeMatrix_mul_gaugeMatrixInv, Matrix.one_mul]

/-- **A split compression datum from fusion tensors.** If the fusion tensors satisfy
`W_s V_t = δ_{st}` and `B^i = ∑_s V_s C_s^i W_s`, then `B` is compressed onto the blocks `C s`
with `z = D_B - ∑_s D_s` zero slots. -/
noncomputable def ofFusionTensors (z : ℕ) (hz : DB = ∑ s ∈ S, D s + z)
    (V : ∀ s, Matrix (Fin DB) (Fin (D s)) ℂ) (W : ∀ s, Matrix (Fin (D s)) (Fin DB) ℂ)
    (hWV : IsBiorthogonal S V W 1) (hB : ∀ i, B i = ∑ s ∈ S, V s * C s i * W s) :
    MultiBlockCompression B S C where
  z := z
  ord := Fintype.equivFinOfCardEq (by simp)
  gauge := (exists_gauge_of_isBiorthogonal hz hWV).choose
  triangular i x y h := by
    rw [hB, conjMatrix_sum_fusionTensors (exists_gauge_of_isBiorthogonal hz hWV).choose_spec]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ fun e => absurd h (by simp [e])
  matched i s := by
    rw [hB, conjMatrix_sum_fusionTensors (exists_gauge_of_isBiorthogonal hz hWV).choose_spec,
      Matrix.blockDiag'_blockDiagonal']
    rfl
  unmatched i t := by
    rw [hB, conjMatrix_sum_fusionTensors (exists_gauge_of_isBiorthogonal hz hWV).choose_spec,
      Matrix.blockDiag'_blockDiagonal']
    rfl

variable {hz : DB = ∑ s ∈ S, D s + z} {hWV : IsBiorthogonal S V W 1}
  {hB : ∀ i, B i = ∑ s ∈ S, V s * C s i * W s}

/-- The compression out of the bond space onto a slot is the given fusion tensor `W_s`. -/
@[simp] theorem left_ofFusionTensors (s : {s // s ∈ S}) :
    (ofFusionTensors z hz V W hWV hB).left s = W s.val :=
  ((exists_gauge_of_isBiorthogonal hz hWV).choose_spec s).1

/-- The compression into the bond space from a slot is the given fusion tensor `V_s`. -/
@[simp] theorem right_ofFusionTensors (s : {s // s ∈ S}) :
    (ofFusionTensors z hz V W hWV hB).right s = V s.val :=
  ((exists_gauge_of_isBiorthogonal hz hWV).choose_spec s).2

/-- The remainder of a datum built from fusion tensors vanishes. -/
@[simp] theorem remainder_ofFusionTensors (i : α) :
    (ofFusionTensors z hz V W hWV hB).remainder i = 0 := by
  simp only [remainder, left_ofFusionTensors, right_ofFusionTensors]
  rw [hB, Finset.univ_eq_attach, Finset.sum_attach S fun s => V s * C s i * W s, sub_self]

end Complex

section Ring

variable {R : Type*} [CommRing R] (f : R →+* ℂ)

/-- **A split compression datum from fusion tensors over a ring.** The letters of `B` and of the
targets are the images of matrices `Bg i` and `Cg s i` over `R`, and the fusion tensors `Vg s`,
`Wg s` over `R` satisfy `W_s V_t = c δ_{st}` and `c B^i = ∑_s V_s C_s^i W_s` for one scalar `c`
with nonzero image. The compression pair of the slot `s` is `V_s` and `c⁻¹ W_s`. -/
noncomputable def ofRingFusionTensors (z : ℕ) (hz : DB = ∑ s ∈ S, D s + z)
    (Bg : α → Matrix (Fin DB) (Fin DB) R) (hB : ∀ i, B i = Matrix.complexOfRing f (Bg i))
    (Cg : ∀ s, α → Matrix (Fin (D s)) (Fin (D s)) R)
    (hC : ∀ s i, C s i = Matrix.complexOfRing f (Cg s i))
    (Vg : ∀ s, Matrix (Fin DB) (Fin (D s)) R) (Wg : ∀ s, Matrix (Fin (D s)) (Fin DB) R)
    (c : R) (hc : f c ≠ 0)
    (hWV : ∀ s ∈ S, ∀ t ∈ S, Wg s * Vg t = Matrix.of fun (i : Fin (D s)) (j : Fin (D t)) =>
      if s = t ∧ (i : ℕ) = j then c else 0)
    (hsplit : ∀ i, c • Bg i = ∑ s ∈ S, Vg s * Cg s i * Wg s) :
    MultiBlockCompression B S C :=
  ofFusionTensors z hz (fun s => Matrix.complexOfRing f (Vg s))
    (fun s => (f c)⁻¹ • Matrix.complexOfRing f (Wg s))
    (fun s hs t ht => by
      rw [Matrix.smul_mul, ← Matrix.complexOfRing_mul, hWV s hs t ht]
      ext i j
      rw [Matrix.smul_apply, Matrix.complexOfRing_apply, Matrix.of_apply, Matrix.of_apply]
      split_ifs <;> simp [hc])
    fun i => by
      simp only [Matrix.mul_smul, hC, ← Matrix.complexOfRing_mul]
      rw [← Finset.smul_sum, ← Matrix.complexOfRing_sum, ← hsplit, Matrix.complexOfRing_smul,
        smul_smul, inv_mul_cancel₀ hc, one_smul, hB]

end Ring

end MultiBlockCompression

end MPSTensor
