/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Compression.ExplicitGauge

/-!
# Compression data from a basis adapted to a flag

When the letters of a tensor `B` do not split, the compression datum needs a basis of the whole
bond space adapted to an invariant flag, not only the fusion tensors of
`TNLean/MPS/FundamentalTheorem/Compression/FusionTensors.lean`. An explicit example is then
given by one invertible matrix over a ring `R` embedded in the complex numbers and the first
coordinate of each block. The ordering of the blocks and the labelling of the bond coordinates
follow from these positions.

## Main definitions

* `MPSTensor.flagEntry`: the entries prescribed on and below the diagonal blocks.
* `MPSTensor.MultiBlockCompression.ofRingFlag`: the compression datum of a flag-adapted basis.
* `MPSTensor.oneSlotPos`: the block positions of a compression with one target.

## Main results

* `MPSTensor.MultiBlockCompression.left_ofRingFlag`,
  `MPSTensor.MultiBlockCompression.right_ofRingFlag`: the compression pair of a slot consists of
  the rows and columns of the two matrices at the coordinates of that slot.
* `MPSTensor.MultiBlockCompression.remainder_ofRingFlag`: the remainder over the ring.
-/

@[expose] public section

open scoped Matrix

namespace MPSTensor

variable {α : Type*} {DB : ℕ} {ι : Type*} [DecidableEq ι] {D : ι → ℕ} {S : Finset ι} {z : ℕ}

section FlagGauge

variable {R : Type*} [CommRing R] (f : R →+* ℂ)

/-- The entries prescribed on and below the diagonal blocks of a compression datum: the matrix
`M s` on the diagonal block of the target slot `s`, and zero elsewhere. -/
def flagEntry (M : ∀ s, Matrix (Fin (D s)) (Fin (D s)) R) :
    BlockSpace D S z → BlockSpace D S z → R
  | ⟨Sum.inl s, p⟩, ⟨Sum.inl t, q⟩ =>
    if h : s.val = t.val ∧ (q : ℕ) < D s.val then M s.val p ⟨q, h.2⟩ else 0
  | _, _ => 0

/-- The bond coordinate of a graded coordinate when the block `b` begins at the coordinate
`pos b`. -/
abbrev flagCoord [NeZero DB] (pos : BlockIndex S z → ℕ) (x : BlockSpace D S z) : Fin DB :=
  Fin.ofNat DB (pos x.1 + (x.2 : ℕ))

/-- The ordering of the blocks by their first coordinates. -/
noncomputable def flagOrd (pos : BlockIndex S z → ℕ) (hpos : Function.Injective pos) :
    BlockIndex S z ≃ Fin (S.card + z) :=
  letI := LinearOrder.lift' pos hpos
  (Fintype.orderIsoFinOfCardEq (BlockIndex S z) (by simp)).toEquiv.symm

omit [DecidableEq ι] in
theorem flagOrd_lt {pos : BlockIndex S z → ℕ} {hpos : Function.Injective pos}
    {b c : BlockIndex S z} (h : flagOrd pos hpos b < flagOrd pos hpos c) : pos b < pos c := by
  let := LinearOrder.lift' pos hpos
  exact (Fintype.orderIsoFinOfCardEq (BlockIndex S z) (by simp)).symm.lt_iff_lt.mp h

namespace MultiBlockCompression

variable {B : MPTensor α (Fin DB)} {C : ∀ s, MPTensor α (Fin (D s))}

/-- **A multi-block compression datum from an adapted basis over a ring** (P5 note,
Theorem 7.7(i)–(iii)). The letters of `B` and of the targets are the images of matrices `Bg i`
and `Cg s i` over `R`. The columns of `Ginv` are a basis adapted to a flag, the block `b`
occupying the columns from `pos b` on, and `G` is the inverse matrix. The one condition is that
`G B^i G⁻¹` has the targets on the diagonal blocks, zero on the zero slots, and zero below. -/
noncomputable def ofRingFlag [NeZero DB] (z : ℕ) (pos : BlockIndex S z → ℕ)
    (hpos : Function.Injective pos)
    (hcoord : Function.Bijective (flagCoord pos : BlockSpace D S z → Fin DB))
    (Bg : α → Matrix (Fin DB) (Fin DB) R) (hB : ∀ i, B i = Matrix.complexOfRing f (Bg i))
    (Cg : ∀ s, α → Matrix (Fin (D s)) (Fin (D s)) R)
    (hC : ∀ s i, C s i = Matrix.complexOfRing f (Cg s i))
    (G Ginv : Matrix (Fin DB) (Fin DB) R) (hG : G * Ginv = 1)
    (hflag : ∀ (i : α) (x y : BlockSpace D S z), pos y.1 ≤ pos x.1 →
      (G * Bg i * Ginv) (flagCoord pos x) (flagCoord pos y) = flagEntry (fun s => Cg s i) x y) :
    MultiBlockCompression B S C :=
  ofRing f (flagOrd pos hpos) (Equiv.ofBijective _ hcoord)
    (gaugeOfRingMatrix f (Equiv.ofBijective _ hcoord) G Ginv hG (mul_eq_one_comm.mp hG))
    (fun i => G * Bg i * Ginv) (fun i => conjMatrix_gaugeOfRingMatrix f _ hG _ (hB i)) Cg hC
    (fun i x y h => (hflag i x y (flagOrd_lt h).le).trans (by
      obtain ⟨b | b, p⟩ := x <;> obtain ⟨c | c, q⟩ := y <;> try rfl
      have hbc : b.val ≠ c.val := fun e => by
        obtain rfl := Subtype.ext e
        exact lt_irrefl _ h
      simp [flagEntry, hbc]))
    (fun i s p q => (hflag i ⟨Sum.inl s, p⟩ ⟨Sum.inl s, q⟩ le_rfl).trans (by simp [flagEntry]))
    fun i t p q => (hflag i ⟨Sum.inr t, p⟩ ⟨Sum.inr t, q⟩ le_rfl).trans rfl

variable {f} [NeZero DB] {pos : BlockIndex S z → ℕ} {hpos : Function.Injective pos}
  {hcoord : Function.Bijective (flagCoord pos : BlockSpace D S z → Fin DB)}
  {Bg : α → Matrix (Fin DB) (Fin DB) R} {hB : ∀ i, B i = Matrix.complexOfRing f (Bg i)}
  {Cg : ∀ s, α → Matrix (Fin (D s)) (Fin (D s)) R}
  {hC : ∀ s i, C s i = Matrix.complexOfRing f (Cg s i)}
  {G Ginv : Matrix (Fin DB) (Fin DB) R} {hG : G * Ginv = 1}
  {hflag : ∀ (i : α) (x y : BlockSpace D S z), pos y.1 ≤ pos x.1 →
      (G * Bg i * Ginv) (flagCoord pos x) (flagCoord pos y) = flagEntry (fun s => Cg s i) x y}

/-- The compression out of the bond space onto the slot `s` consists of the rows of `G` that
belong to `s`. -/
theorem left_ofRingFlag (s : {s // s ∈ S}) :
    (ofRingFlag f z pos hpos hcoord Bg hB Cg hC G Ginv hG hflag).left s =
      Matrix.complexOfRing f (G.submatrix (fun i => flagCoord pos ⟨Sum.inl s, i⟩) id) :=
  left_gaugeOfMatrix (ofRingFlag f z pos hpos hcoord Bg hB Cg hC G Ginv hG hflag)
    (hG := Matrix.complexOfRing_mul_eq_one f hG)
    (hG' := Matrix.complexOfRing_mul_eq_one f (mul_eq_one_comm.mp hG)) rfl s

/-- The compression into the bond space from the slot `s` consists of the columns of `G⁻¹` that
belong to `s`. -/
theorem right_ofRingFlag (s : {s // s ∈ S}) :
    (ofRingFlag f z pos hpos hcoord Bg hB Cg hC G Ginv hG hflag).right s =
      Matrix.complexOfRing f (Ginv.submatrix id fun j => flagCoord pos ⟨Sum.inl s, j⟩) :=
  right_gaugeOfMatrix (ofRingFlag f z pos hpos hcoord Bg hB Cg hC G Ginv hG hflag)
    (hG := Matrix.complexOfRing_mul_eq_one f hG)
    (hG' := Matrix.complexOfRing_mul_eq_one f (mul_eq_one_comm.mp hG)) rfl s

/-- The remainder of a datum built from a flag-adapted basis is the image of the corresponding
matrix over `R`. -/
theorem remainder_ofRingFlag (i : α) :
    (ofRingFlag f z pos hpos hcoord Bg hB Cg hC G Ginv hG hflag).remainder i =
      Matrix.complexOfRing f (Bg i - ∑ s : {s // s ∈ S},
        Ginv.submatrix id (fun j => flagCoord pos ⟨Sum.inl s, j⟩) * Cg s.val i *
          G.submatrix (fun j => flagCoord pos ⟨Sum.inl s, j⟩) id) := by
  simp only [remainder, left_ofRingFlag, right_ofRingFlag, hB, hC, Matrix.complexOfRing_sub,
    Matrix.complexOfRing_sum, Matrix.complexOfRing_mul]

end MultiBlockCompression

/-- The block positions of a compression with one target of bond dimension `n`: the target first,
then the zero slots in order. -/
abbrev oneSlotPos (n : ℕ) {z : ℕ} : BlockIndex oneSlot z → ℕ := Sum.elim (fun _ => 0) fun t => n + t

end FlagGauge

end MPSTensor
