/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Compression.SplitUniqueness
import TNLean.MPS.FundamentalTheorem.Compression.UniquenessSameFlag

/-!
# The multiplicity gauge of split multi-block reductions

Let `P` and `Q` be two split reductions of the same tensor `B` onto the same family of nonzero
irreducible blocks `C s`, `s ∈ S`, with coordinate changes `g` and
`g_tilde`, and let $h = \tilde g g^{-1}$ be their relative gauge. The block $h_{b'b}$ intertwines
the diagonal block at `b` with that at `b'`, so it vanishes between blocks that are not gauge
related and between a block slot and a zero slot. This module proves the remaining clause of the
bare uniqueness of split compressions (blueprint `prop:asym_uniq_split`, *Uniqueness of split
compressions, bare form*): `h` mixes the `m_c` copies of one gauge class `c` by an invertible
`m_c × m_c` matrix composed with intertwiners, and the zero slots by an invertible matrix.

**Gauge classes.** A gauge class is encoded by a representative block slot `s₀`: the class is the
set `gaugeClass C s₀` of block slots `t` with `C s₀` gauge related to `C t`. For every `t` in the
class an invertible intertwiner `Y_t` from `C s₀` to `C t`, with `C t i * Y_t = Y_t * C s₀ i`, is
chosen once (`classIntertwiner`, with inverse `classIntertwinerInv`). For `t, t'` in the class the
block of `h` is
$$h_{t't} = \mu_{t't}\, Y_{t'} Y_t^{-1},$$
and the coefficient matrix `μ = classMatrix P Q s₀` is invertible, with inverse the coefficient
matrix `classMatrix Q P s₀` of $h^{-1} = g \tilde g^{-1}$, for the same choice of intertwiners.

**Zero slots.** The zero-slot block `zeroSlotBlock h`, a `Q.z × P.z` matrix, has the two-sided
inverse `zeroSlotBlock h⁻¹`; this is the element of $\mathrm{GL}_z(\mathbb C)$ of the proposition.
The two numbers of zero slots agree by the uniqueness of the blocks (blueprint
`thm:asym_uniq_blocks`, *The blocks are unique*; `MPSTensor.MultiBlockCompression.z_eq`); the
statement is phrased with the two rectangular zero-slot blocks so that no transport along that
equality is needed.

## Main definitions

* `MPSTensor.gaugeClass`: the block slots gauge related to a representative.
* `MPSTensor.classIntertwiner`, `MPSTensor.classIntertwinerInv`: the chosen intertwiners `Y_t` and
  their inverses.
* `MPSTensor.zeroSlotBlock`: the block of a matrix between the zero slots.
* `MPSTensor.classCoeff`: the class coefficient matrix of a matrix between two block diagonal forms.
* `MPSTensor.MultiBlockCompression.classMatrix`: the coefficient matrix `μ` of one gauge class for
  the relative gauge of two split reductions.

## Main statements

* `MPSTensor.MultiBlockCompression.blockEntry_eq_zero_of_mem_gaugeClass_of_notMem`,
  `MPSTensor.MultiBlockCompression.blockEntry_eq_zero_of_notMem_gaugeClass_of_mem`: the relative
  gauge is block diagonal with respect to the partition into gauge classes.
* `MPSTensor.MultiBlockCompression.blockEntry_relativeGauge_eq_classMatrix_smul`:
  $h_{t't} = \mu_{t't} Y_{t'} Y_t^{-1}$.
* `MPSTensor.MultiBlockCompression.classMatrix_mul_classMatrix`,
  `MPSTensor.MultiBlockCompression.isUnit_classMatrix`: the coefficient matrix is invertible.
* `MPSTensor.MultiBlockCompression.zeroSlotBlock_relativeGauge_mul_zeroSlotBlock_relativeGauge`: the
  zero-slot block of `h` is invertible, with inverse the zero-slot block of $h^{-1}$.

## References

Blueprint `prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*; *The asymmetric
fundamental theorem of matrix product states*, Proposition 6.12.
-/

open scoped Matrix

namespace MPSTensor

variable {d : ℕ}

/-! ### Gauge classes and their intertwiners -/

section Classes

variable {ι : Type*} {D : ι → ℕ} {S : Finset ι} {C : ∀ s, MPSTensor d (D s)}

variable (C) in
/-- The **gauge class** of a block slot `s₀`: the block slots `t` with `C s₀` gauge related to `C t`
(blueprint `prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*). -/
noncomputable def gaugeClass (s₀ : {s // s ∈ S}) : Finset {s // s ∈ S} := by
  classical
  exact Finset.univ.filter fun t => IsGaugeRelated (C s₀.val) (C t.val)

theorem mem_gaugeClass {s₀ t : {s // s ∈ S}} :
    t ∈ gaugeClass C s₀ ↔ IsGaugeRelated (C s₀.val) (C t.val) := by
  unfold gaugeClass
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

variable (C) in
/-- The chosen inverse `Y_t⁻¹` of the intertwiner of a member `t` of the gauge class of `s₀`: an
invertible matrix with `C s₀ i * Y_t⁻¹ = Y_t⁻¹ * C t i`. -/
noncomputable def classIntertwinerInv (s₀ : {s // s ∈ S}) (t : gaugeClass C s₀) :
    Matrix (Fin (D s₀.val)) (Fin (D t.val.val)) ℂ :=
  (mem_gaugeClass.mp t.property).choose

variable (C) in
/-- The chosen **intertwiner** `Y_t` from `C s₀` to a member `t` of its gauge class:
`C t i * Y_t = Y_t * C s₀ i`. -/
noncomputable def classIntertwiner (s₀ : {s // s ∈ S}) (t : gaugeClass C s₀) :
    Matrix (Fin (D t.val.val)) (Fin (D s₀.val)) ℂ :=
  (mem_gaugeClass.mp t.property).choose_spec.choose

theorem classIntertwinerInv_mul_classIntertwiner (s₀ : {s // s ∈ S}) (t : gaugeClass C s₀) :
    classIntertwinerInv C s₀ t * classIntertwiner C s₀ t = 1 :=
  (mem_gaugeClass.mp t.property).choose_spec.choose_spec.1

theorem classIntertwiner_mul_classIntertwinerInv (s₀ : {s // s ∈ S}) (t : gaugeClass C s₀) :
    classIntertwiner C s₀ t * classIntertwinerInv C s₀ t = 1 :=
  (mem_gaugeClass.mp t.property).choose_spec.choose_spec.2.1

theorem mul_classIntertwinerInv (s₀ : {s // s ∈ S}) (t : gaugeClass C s₀) (i : Fin d) :
    C s₀.val i * classIntertwinerInv C s₀ t = classIntertwinerInv C s₀ t * C t.val.val i :=
  (mem_gaugeClass.mp t.property).choose_spec.choose_spec.2.2 i

/-- The chosen intertwiner intertwines: `C t i * Y_t = Y_t * C s₀ i`. -/
theorem mul_classIntertwiner (s₀ : {s // s ∈ S}) (t : gaugeClass C s₀) (i : Fin d) :
    C t.val.val i * classIntertwiner C s₀ t = classIntertwiner C s₀ t * C s₀.val i := by
  set X := classIntertwinerInv C s₀ t
  set Y := classIntertwiner C s₀ t
  calc C t.val.val i * Y = Y * (X * C t.val.val i) * Y := by
        rw [← Matrix.mul_assoc, classIntertwiner_mul_classIntertwinerInv, Matrix.one_mul]
    _ = Y * C s₀.val i := by
        rw [← mul_classIntertwinerInv, Matrix.mul_assoc, Matrix.mul_assoc,
          classIntertwinerInv_mul_classIntertwiner, Matrix.mul_one]

end Classes

/-! ### Block multiplication -/

section Blocks

variable {ι : Type*} {D : ι → ℕ} {S : Finset ι} {C : ∀ s, MPSTensor d (D s)} [DecidableEq ι]
variable {z z' z'' : ℕ}

/-- The entries of a block are the entries of the matrix at the coordinates of the two slots. -/
theorem blockEntry_apply (X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ)
    (b' : BlockIndex S z') (b : BlockIndex S z) (i : Fin (slotSize D b'))
    (j : Fin (slotSize D b)) : blockEntry X b' b i j = X ⟨b', i⟩ ⟨b, j⟩ := by
  simp [blockEntry, Matrix.mul_apply, Matrix.blockProj, Matrix.blockEmbed]

/-- **Block multiplication**: the block of a product is the sum over the intermediate slots of
the products of blocks. -/
theorem blockEntry_mul (X : Matrix (BlockSpace D S z'') (BlockSpace D S z') ℂ)
    (Y : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ) (b'' : BlockIndex S z'')
    (b : BlockIndex S z) :
    blockEntry (X * Y) b'' b = ∑ b', blockEntry X b'' b' * blockEntry Y b' b := by
  calc blockEntry (X * Y) b'' b =
        Matrix.blockProj (slotSize D) b'' * X * Y * Matrix.blockEmbed (slotSize D) b := by
        simp only [blockEntry, Matrix.mul_assoc]
    _ = _ := by
        rw [blockProj_mul_eq_sum, Matrix.sum_mul, Matrix.sum_mul]
        simp only [blockEntry, Matrix.mul_assoc]

/-- The diagonal blocks of the identity are identities. -/
theorem blockEntry_one_self (b : BlockIndex S z) :
    blockEntry (1 : Matrix (BlockSpace D S z) (BlockSpace D S z) ℂ) b b = 1 := by
  rw [blockEntry, Matrix.mul_one, Matrix.blockProj_mul_blockEmbed_self]

/-- The off-diagonal blocks of the identity vanish. -/
theorem blockEntry_one_of_ne {b' b : BlockIndex S z} (h : b' ≠ b) :
    blockEntry (1 : Matrix (BlockSpace D S z) (BlockSpace D S z) ℂ) b' b = 0 := by
  rw [blockEntry, Matrix.mul_one, Matrix.blockProj_mul_blockEmbed_of_ne h]

/-- The block of a matrix between the zero slots: its entries at the coordinates of the zero
slots, a `z' × z` matrix. -/
def zeroSlotBlock (X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ) :
    Matrix (Fin z') (Fin z) ℂ :=
  Matrix.of fun t' t => X ⟨Sum.inr t', 0⟩ ⟨Sum.inr t, 0⟩

/-- The zero-slot block of the identity is the identity. -/
theorem zeroSlotBlock_one :
    zeroSlotBlock (1 : Matrix (BlockSpace D S z) (BlockSpace D S z) ℂ) = 1 := by
  ext t' t
  by_cases h : t' = t
  · subst h
    simp [zeroSlotBlock]
  · rw [zeroSlotBlock, Matrix.of_apply, Matrix.one_apply_ne, Matrix.one_apply_ne h]
    intro he
    exact h (Sum.inr_injective (congrArg Sigma.fst he))

/-- If the rows of `X` at the zero slots have no nonzero block at a block slot, the zero-slot
block of `X * Y` is the product of the zero-slot blocks. -/
theorem zeroSlotBlock_mul (X : Matrix (BlockSpace D S z'') (BlockSpace D S z') ℂ)
    (Y : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ)
    (hX : ∀ (t : Fin z'') (s : {s // s ∈ S}), blockEntry X (Sum.inr t) (Sum.inl s) = 0) :
    zeroSlotBlock (X * Y) = zeroSlotBlock X * zeroSlotBlock Y := by
  ext t' t
  have h0 : ∀ (s : {s // s ∈ S}) (p : Fin (D s.val)),
      X ⟨Sum.inr t', 0⟩ ⟨Sum.inl s, p⟩ = 0 := fun s p => by
    rw [← blockEntry_apply X (Sum.inr t') (Sum.inl s) 0 p, hX]
    rfl
  simp [zeroSlotBlock, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sum_type, h0]

end Blocks

/-! ### Class coefficients and intertwiner block structure -/

section Intertwiners

variable {ι : Type*} [DecidableEq ι] {D : ι → ℕ} {S : Finset ι}
  {C : ∀ s, MPSTensor d (D s)} {z z' : ℕ}

variable (C) in
/-- **The class coefficients** of a matrix between two block diagonal forms: for `t, t'` in
the gauge class of `s₀`, `(D_{s₀})⁻¹ tr (Y_{t'}⁻¹ X_{t't} Y_t)`, where `Y_t` are the chosen
intertwiners `classIntertwiner`. For the relative gauge of two split reductions this is
`MultiBlockCompression.classMatrix`. -/
noncomputable def classCoeff (X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ)
    (s₀ : {s // s ∈ S}) : Matrix (gaugeClass C s₀) (gaugeClass C s₀) ℂ :=
  Matrix.of fun t' t => (D s₀.val : ℂ)⁻¹ *
    (classIntertwinerInv C s₀ t' * blockEntry X (Sum.inl t'.val) (Sum.inl t.val) *
      classIntertwiner C s₀ t).trace

/-- **Within a gauge class the entries are class coefficients**: an intertwiner of the block
diagonal forms has block entry `classCoeff C X s₀ t' t • Y_{t'} Y_t⁻¹` between two members of the
gauge class of `s₀`. No nonzero letter is needed (for `D s₀ = 0` both sides are empty matrices). -/
theorem blockEntry_inl_inl_eq_classCoeff_smul_of_mul_blockDiagonal'_eq
    (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s))
    {X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ}
    (hX : ∀ i, X * Matrix.blockDiagonal' (blockOf (z := z) D C i) =
      Matrix.blockDiagonal' (blockOf (z := z') D C i) * X)
    (s₀ : {s // s ∈ S}) (t' t : gaugeClass C s₀) :
    blockEntry X (Sum.inl t'.val) (Sum.inl t.val) =
      classCoeff C X s₀ t' t • (classIntertwiner C s₀ t' * classIntertwinerInv C s₀ t) := by
  set Y' := classIntertwiner C s₀ t'
  set X' := classIntertwinerInv C s₀ t'
  set Y := classIntertwiner C s₀ t
  set Xi := classIntertwinerInv C s₀ t
  set E := blockEntry X (Sum.inl t'.val) (Sum.inl t.val) with hEdef
  have hE : ∀ i, E * C t.val.val i = C t'.val.val i * E := fun i =>
    blockEntry_mul_eq_of_mul_blockDiagonal' (hX i) (Sum.inl t'.val) (Sum.inl t.val)
  obtain ⟨ν, hν⟩ := exists_eq_smul_one_of_intertwines (hirr _ s₀.property) (X := X' * E * Y)
    fun i => by
      calc X' * E * Y * C s₀.val i = X' * (E * (Y * C s₀.val i)) := by
            simp only [Matrix.mul_assoc]
        _ = X' * (E * C t.val.val i) * Y := by
            rw [← mul_classIntertwiner]
            simp only [Matrix.mul_assoc, Y]
        _ = C s₀.val i * X' * E * Y := by
            rw [hE, mul_classIntertwinerInv]
            simp only [Matrix.mul_assoc, X']
        _ = C s₀.val i * (X' * E * Y) := by simp only [Matrix.mul_assoc]
  have hE' : E = ν • (Y' * Xi) := by
    calc E = Y' * (X' * E * Y) * Xi := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, classIntertwiner_mul_classIntertwinerInv,
            Matrix.one_mul, Matrix.mul_assoc, classIntertwiner_mul_classIntertwinerInv,
            Matrix.mul_one]
      _ = ν • (Y' * Xi) := by rw [hν, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  by_cases hD : D s₀.val = 0
  · have : IsEmpty (Fin (D s₀.val)) := by rw [hD]; infer_instance
    have h0 : Y' * Xi = 0 := by
      ext a b
      simp [Matrix.mul_apply]
    rw [hE', h0, smul_zero, smul_zero]
  · have hD0 : (D s₀.val : ℂ) ≠ 0 := by exact_mod_cast hD
    have hμ : classCoeff C X s₀ t' t = ν := by
      rw [classCoeff, Matrix.of_apply, hν, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hD0, mul_one]
    rw [hE', hμ]

/-- Applying an intertwiner `X` to a matrix `N` and projecting onto a member `t'` of a gauge class
restricts the block sum to the gauge class of `s₀` weighted by `classCoeff C X s₀`. -/
theorem classIntertwinerInv_mul_blockProj_mul
    (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0)
    {X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ}
    (hX : ∀ i, X * Matrix.blockDiagonal' (blockOf (z := z) D C i) =
      Matrix.blockDiagonal' (blockOf (z := z') D C i) * X)
    {κ : Type*} (N : Matrix (BlockSpace D S z) κ ℂ)
    (s₀ : {s // s ∈ S}) (t' : gaugeClass C s₀) :
    classIntertwinerInv C s₀ t' *
        (Matrix.blockProj (slotSize D) (Sum.inl t'.val : BlockIndex S z') * (X * N)) =
      ∑ s : gaugeClass C s₀, classCoeff C X s₀ t' s •
        (classIntertwinerInv C s₀ s *
          (Matrix.blockProj (slotSize D) (Sum.inl s.val : BlockIndex S z) * N)) := by
  have hz : ∑ u : Fin z, blockEntry X (Sum.inl t'.val) (Sum.inr u) *
      (Matrix.blockProj (slotSize D) (Sum.inr u) * N) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      rw [blockEntry_inl_inr_eq_zero_of_mul_blockDiagonal'_eq hX t'.val (hlet _ t'.val.property)
        (hirr _ t'.val.property) u, Matrix.zero_mul]
  have hrow : Matrix.blockProj (slotSize D) (Sum.inl t'.val : BlockIndex S z') * (X * N) =
      ∑ s : gaugeClass C s₀, blockEntry X (Sum.inl t'.val) (Sum.inl s.val) *
        (Matrix.blockProj (slotSize D) (Sum.inl s.val : BlockIndex S z) * N) := by
    rw [← Matrix.mul_assoc, blockProj_mul_eq_sum, Matrix.sum_mul, Fintype.sum_sum_type]
    simp only [Matrix.mul_assoc]
    rw [hz, add_zero, ← Finset.sum_subset (Finset.subset_univ (gaugeClass C s₀))
      (fun s _ hs => by
        rw [blockEntry_inl_inl_eq_zero_of_mul_blockDiagonal'_eq hX (hirr _ t'.val.property)
          (hirr _ s.property)
          (fun h => hs (mem_gaugeClass.mpr ((mem_gaugeClass.mp t'.property).trans h))),
          Matrix.zero_mul]), ← Finset.sum_coe_sort]
  rw [hrow, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [blockEntry_inl_inl_eq_classCoeff_smul_of_mul_blockDiagonal'_eq hirr hX s₀ t' s,
    Matrix.smul_mul, Matrix.mul_smul]
  simp only [← Matrix.mul_assoc, classIntertwinerInv_mul_classIntertwiner, Matrix.one_mul]

/-- **Class coefficients multiply**: for intertwiners `X` and `Y` in the two directions with
`X Y = 1`, the class coefficient matrices satisfy `μ_X μ_Y = 1` on every gauge class. -/
theorem classCoeff_mul_classCoeff_of_mul_blockDiagonal'_eq
    (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0)
    {X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ}
    (hX : ∀ i, X * Matrix.blockDiagonal' (blockOf (z := z) D C i) =
      Matrix.blockDiagonal' (blockOf (z := z') D C i) * X)
    {Y : Matrix (BlockSpace D S z) (BlockSpace D S z') ℂ}
    (hY : ∀ i : Fin d, Y * Matrix.blockDiagonal' (blockOf (z := z') D C i) =
      Matrix.blockDiagonal' (blockOf (z := z) D C i) * Y)
    (hXY : X * Y = 1) (s₀ : {s // s ∈ S}) : classCoeff C X s₀ * classCoeff C Y s₀ = 1 := by
  have : NeZero (D s₀.val) := ⟨(dim_pos_of_exists_ne_zero (hlet _ s₀.property)).ne'⟩
  ext t' t
  let N := Y * Matrix.blockEmbed (slotSize D) (Sum.inl t.val : BlockIndex S z') *
    classIntertwiner C s₀ t
  have hconj : classIntertwinerInv C s₀ t' *
      blockEntry (1 : Matrix (BlockSpace D S z') (BlockSpace D S z') ℂ) (Sum.inl t'.val)
        (Sum.inl t.val) * classIntertwiner C s₀ t =
      (classCoeff C X s₀ * classCoeff C Y s₀) t' t • (1 : Matrix (Fin (D s₀.val)) _ ℂ) := by
    have hL : classIntertwinerInv C s₀ t' *
        (Matrix.blockProj (slotSize D) (Sum.inl t'.val : BlockIndex S z') * (X * N)) =
        classIntertwinerInv C s₀ t' *
          blockEntry (1 : Matrix (BlockSpace D S z') (BlockSpace D S z') ℂ) (Sum.inl t'.val)
            (Sum.inl t.val) * classIntertwiner C s₀ t := by
      simp only [N, blockEntry, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ X Y, hXY]
    rw [← hL, classIntertwinerInv_mul_blockProj_mul hirr hlet hX N s₀ t',
      Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hR : Matrix.blockProj (slotSize D) (Sum.inl s.val : BlockIndex S z) * N =
        blockEntry Y (Sum.inl s.val) (Sum.inl t.val) * classIntertwiner C s₀ t := by
      simp only [N, blockEntry, Matrix.mul_assoc]
    rw [hR, blockEntry_inl_inl_eq_classCoeff_smul_of_mul_blockDiagonal'_eq hirr hY s₀ s t]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      classIntertwinerInv_mul_classIntertwiner, Matrix.one_mul, smul_smul]
  by_cases htt : t' = t
  · subst htt
    rw [blockEntry_one_self, Matrix.mul_one, classIntertwinerInv_mul_classIntertwiner] at hconj
    rw [Matrix.one_apply_eq]
    exact smul_left_injective ℂ one_ne_zero (hconj.symm.trans (one_smul ℂ _).symm)
  · have hne : (Sum.inl t'.val : BlockIndex S z') ≠ Sum.inl t.val := fun h =>
      htt (Subtype.ext (Sum.inl_injective h))
    rw [blockEntry_one_of_ne hne, Matrix.mul_zero, Matrix.zero_mul] at hconj
    rw [Matrix.one_apply_ne htt]
    exact (smul_eq_zero.mp hconj.symm).resolve_right one_ne_zero

/-- **Zero-slot blocks multiply**: for an intertwiner `X` and any `Y` with `X Y = 1`, the
zero-slot blocks satisfy `X₀ Y₀ = 1`. Only the blocks of positive size need a nonzero letter. -/
theorem zeroSlotBlock_mul_zeroSlotBlock_of_mul_blockDiagonal'_eq
    (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s))
    (hlet₀ : ∀ s ∈ S, 0 < D s → ∃ i, C s i ≠ 0)
    {X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ}
    (hX : ∀ i, X * Matrix.blockDiagonal' (blockOf (z := z) D C i) =
      Matrix.blockDiagonal' (blockOf (z := z') D C i) * X)
    {Y : Matrix (BlockSpace D S z) (BlockSpace D S z') ℂ}
    (hXY : X * Y = 1) : zeroSlotBlock X * zeroSlotBlock Y = 1 := by
  have h0 : ∀ (u : Fin z') (s : {s // s ∈ S}), blockEntry X (Sum.inr u) (Sum.inl s) = 0 := by
    intro u s
    rcases Nat.eq_zero_or_pos (D s.val) with hD | hD
    · ext a b
      exact absurd b.isLt (by change ¬ (b : ℕ) < D s.val; omega)
    · exact blockEntry_inr_inl_eq_zero_of_mul_blockDiagonal'_eq hX u s (hlet₀ _ s.property hD)
        (hirr _ s.property)
  rw [← zeroSlotBlock_mul _ _ h0, hXY, zeroSlotBlock_one]

end Intertwiners

/-! ### The relative gauge of two split reductions -/

variable {ι : Type*} {D : ι → ℕ} {S : Finset ι} {C : ∀ s, MPSTensor d (D s)} [DecidableEq ι]

namespace MultiBlockCompression

variable {DB : ℕ} {B : MPSTensor d DB} (P Q : MultiBlockCompression B S C)

/-- The relative gauges in the two directions are mutually inverse, $h h^{-1} = 1$ with
$h^{-1} = g \tilde g^{-1}$. -/
theorem relativeGauge_mul_relativeGauge : P.relativeGauge Q * Q.relativeGauge P = 1 := by
  rw [relativeGauge, relativeGauge, Matrix.mul_assoc, ← Matrix.mul_assoc (gaugeMatrixInv P.gauge),
    gaugeMatrixInv_mul_gaugeMatrix, Matrix.one_mul, gaugeMatrix_mul_gaugeMatrixInv]

/-- The **coefficient matrix** `μ` of the gauge class of `s₀` (blueprint `prop:asym_uniq_split`,
*Uniqueness of split compressions, bare form*):
$\mu_{t't} = \operatorname{tr}(Y_{t'}^{-1} h_{t't} Y_t)/D_{s_0}$ for `t, t'` in the class, where `h`
is the relative gauge of `P` and `Q` and `Y_t` are the chosen intertwiners. For split reductions
$h_{t't} = \mu_{t't} Y_{t'} Y_t^{-1}$ (`blockEntry_relativeGauge_eq_classMatrix_smul`). -/
noncomputable def classMatrix (s₀ : {s // s ∈ S}) :
    Matrix (gaugeClass C s₀) (gaugeClass C s₀) ℂ :=
  classCoeff C (P.relativeGauge Q) s₀

variable {P Q}

/-- For two split reductions, the relative gauge intertwines the block-diagonal forms. -/
private theorem relativeGauge_mul_blockDiagonal' (hP : P.remainder = 0) (hQ : Q.remainder = 0) :
    ∀ i, P.relativeGauge Q * Matrix.blockDiagonal' (blockOf (z := P.z) D C i) =
      Matrix.blockDiagonal' (blockOf (z := Q.z) D C i) * P.relativeGauge Q := fun i => by
  rw [← (P.remainder_eq_zero_iff_conjMatrix_eq_blockDiagonal').mp hP i,
    ← (Q.remainder_eq_zero_iff_conjMatrix_eq_blockDiagonal').mp hQ i,
    relativeGauge_mul_conjMatrix]

/-- **The relative gauge does not mix a gauge class with its complement** (blueprint
`prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*): the block from a block slot
outside the class of `s₀` to a member of the class vanishes. -/
theorem blockEntry_eq_zero_of_mem_gaugeClass_of_notMem (hP : P.remainder = 0)
    (hQ : Q.remainder = 0) (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction
    (C s)) {s₀ t' s : {s // s ∈ S}}
    (ht' : t' ∈ gaugeClass C s₀) (hs : s ∉ gaugeClass C s₀) :
    blockEntry (P.relativeGauge Q) (Sum.inl t') (Sum.inl s) = 0 :=
  blockEntry_eq_zero_of_not_isGaugeRelated hP hQ (hirr _ t'.property) (hirr _ s.property) fun h =>
    hs (mem_gaugeClass.mpr ((mem_gaugeClass.mp ht').trans h))

/-- The block from a member of the class of `s₀` to a block slot outside the class vanishes. -/
theorem blockEntry_eq_zero_of_notMem_gaugeClass_of_mem (hP : P.remainder = 0)
    (hQ : Q.remainder = 0) (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction
    (C s)) {s₀ s t : {s // s ∈ S}}
    (hs : s ∉ gaugeClass C s₀) (ht : t ∈ gaugeClass C s₀) :
    blockEntry (P.relativeGauge Q) (Sum.inl s) (Sum.inl t) = 0 :=
  blockEntry_eq_zero_of_not_isGaugeRelated hP hQ (hirr _ s.property) (hirr _ t.property) fun h =>
    hs (mem_gaugeClass.mpr ((mem_gaugeClass.mp ht).trans h.symm))

/-- **Within a gauge class the relative gauge is the coefficient matrix composed with intertwiners**
(blueprint `prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*): for two split
reductions and `t, t'` in the class of `s₀`, $h_{t't} = \mu_{t't}\, Y_{t'} Y_t^{-1}$. -/
theorem blockEntry_relativeGauge_eq_classMatrix_smul (hP : P.remainder = 0)
    (hQ : Q.remainder = 0) (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (_hlet : ∀ s ∈ S,
    ∃ i, C s i ≠ 0)
    (s₀ : {s // s ∈ S}) (t' t : gaugeClass C s₀) :
    blockEntry (P.relativeGauge Q) (Sum.inl t'.val) (Sum.inl t.val) =
      P.classMatrix Q s₀ t' t • (classIntertwiner C s₀ t' * classIntertwinerInv C s₀ t) :=
  blockEntry_inl_inl_eq_classCoeff_smul_of_mul_blockDiagonal'_eq hirr
    (relativeGauge_mul_blockDiagonal' hP hQ) s₀ t' t

/-- **The coefficient matrices of the two directions are mutually inverse** (blueprint
`prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*): for two split reductions,
the coefficient matrix of `h = g_tilde g⁻¹` on the gauge class of `s₀` times that of
`h⁻¹ = g g_tilde⁻¹` is the identity. -/
theorem classMatrix_mul_classMatrix (hP : P.remainder = 0) (hQ : Q.remainder = 0)
    (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0)
    (s₀ : {s // s ∈ S}) :
    P.classMatrix Q s₀ * Q.classMatrix P s₀ = 1 :=
  classCoeff_mul_classCoeff_of_mul_blockDiagonal'_eq hirr hlet
    (relativeGauge_mul_blockDiagonal' hP hQ) (relativeGauge_mul_blockDiagonal' hQ hP)
    (P.relativeGauge_mul_relativeGauge Q) s₀

/-- **The multiplicity gauge of one gauge class is invertible** (blueprint `prop:asym_uniq_split`,
*Uniqueness of split compressions, bare form*, the $\mathrm{GL}_{m_c}$ clause): for two split
reductions onto nonzero irreducible blocks, the coefficient matrix of
every gauge class is invertible. -/
theorem isUnit_classMatrix (hP : P.remainder = 0) (hQ : Q.remainder = 0)
    (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0)
    (s₀ : {s // s ∈ S}) :
    IsUnit (P.classMatrix Q s₀) :=
  ⟨⟨P.classMatrix Q s₀, Q.classMatrix P s₀, classMatrix_mul_classMatrix hP hQ hirr hlet s₀,
    classMatrix_mul_classMatrix hQ hP hirr hlet s₀⟩, rfl⟩

/-- **The zero slots are mixed by an invertible matrix** (blueprint `prop:asym_uniq_split`,
*Uniqueness of split compressions, bare form*, the $\mathrm{GL}_z$ clause): for two split reductions
onto nonzero irreducible blocks, the zero-slot block of `h = g_tilde g⁻¹` times that of
`h⁻¹ = g g_tilde⁻¹` is the identity. -/
theorem zeroSlotBlock_relativeGauge_mul_zeroSlotBlock_relativeGauge (hP : P.remainder = 0)
    (hQ : Q.remainder = 0) (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s))
    (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0) :
    zeroSlotBlock (P.relativeGauge Q) * zeroSlotBlock (Q.relativeGauge P) = 1 :=
  zeroSlotBlock_mul_zeroSlotBlock_of_mul_blockDiagonal'_eq hirr (fun s hs _ => hlet s hs)
    (relativeGauge_mul_blockDiagonal' hP hQ) (P.relativeGauge_mul_relativeGauge Q)

/-- **The zero-slot block of the relative gauge has a two-sided inverse** (blueprint
`prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*, the $\mathrm{GL}_z$ clause):
the zero-slot block of `h⁻¹` is a left and a right inverse of that of `h`. -/
theorem zeroSlotBlock_relativeGauge_mul_eq_one_and_mul_eq_one (hP : P.remainder = 0)
    (hQ : Q.remainder = 0) (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s))
    (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0) :
    zeroSlotBlock (P.relativeGauge Q) * zeroSlotBlock (Q.relativeGauge P) = 1 ∧
      zeroSlotBlock (Q.relativeGauge P) * zeroSlotBlock (P.relativeGauge Q) = 1 :=
  ⟨zeroSlotBlock_relativeGauge_mul_zeroSlotBlock_relativeGauge hP hQ hirr hlet,
    zeroSlotBlock_relativeGauge_mul_zeroSlotBlock_relativeGauge hQ hP hirr hlet⟩

end MultiBlockCompression

end MPSTensor
