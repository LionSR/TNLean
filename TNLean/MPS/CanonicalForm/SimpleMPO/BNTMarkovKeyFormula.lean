/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPO.BNTThreeSiteCollapse
public import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousLeftInverse
public import TNLean.MPS.Operator.Defs
public import TNLean.MPS.Operator.Simple.HayashiSectorComparison

/-!
# Comparison of BNT and quantum-Markov sectors

This module compares the outer inverse contraction of a finite family of
basis-of-normal-tensors sectors with the blocks of a chosen quantum-Markov
decomposition of the same three-site operator.

The comparison is the entrywise form of the principal identity in
arXiv:1606.00608, Appendix C.2, lines 1719--1732.  The Markov weight remains
explicit; no nonvanishing, positivity, saturated-area-law, zero-correlation-
length, or sector-ownership hypothesis enters the identity.

**Local fix (tail index):** The closing entry is $R_s(\beta_3,\alpha_1)$, as
forced by the matrix-unit trace identity. This corrects the orientation of the
single-sector display at arXiv:1606.00608, lines 1422--1438; see
`docs/paper-gaps/cpgsv17_mpdo_sal_zcl_eta_local_structure.tex`. Applies to
`isMPOBlockLeftInverse_bnt_markov_key_formula`,
`isMPOBlockLeftInverse_bnt_markov_offdiagonal`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPOTensor

variable {d g : ℕ} {dim : Fin g → ℕ}

/-- The left factor obtained by contracting a simultaneous block inverse with
the left density matrix in a quantum-Markov sector.

Source: arXiv:1606.00608, Appendix C.2, lines 1719--1725. -/
def bntMarkovLeftFactor
    {ρ : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ}
    (C : Matrix (MPSTensor.BlockEntryIndex dim) (Fin d × Fin d) ℂ)
    (hη : EtaStructure ρ) (x : MPSTensor.BlockEntryIndex dim)
    (k : Fin hη.m) (l l' : Fin (hη.dL k)) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d,
    C x (i, j) * hη.ρ_left k (i, l) (j, l')

/-- The right factor obtained by contracting a simultaneous block inverse with
the right density matrix in a quantum-Markov sector.

Source: arXiv:1606.00608, Appendix C.2, lines 1719--1725. -/
def bntMarkovRightFactor
    {ρ : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ}
    (C : Matrix (MPSTensor.BlockEntryIndex dim) (Fin d × Fin d) ℂ)
    (hη : EtaStructure ρ) (x : MPSTensor.BlockEntryIndex dim)
    (k : Fin hη.m) (r r' : Fin (hη.dR k)) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d,
    C x (i, j) * hη.ρ_right k (r, i) (r', j)

/-- The outer inverse contraction, expressed in quantum-Markov coordinates.
It vanishes between distinct Markov sectors; within sector `k` it is the
weight `p_k` times the product of the left and right factors.

Source: arXiv:1606.00608, Appendix C.2, lines 1719--1725. -/
theorem outerInverseContraction_markov_block
    {ρ : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ}
    (C : Matrix (MPSTensor.BlockEntryIndex dim) (Fin d × Fin d) ℂ)
    (hη : EtaStructure ρ) (x y : MPSTensor.BlockEntryIndex dim)
    (k k' : Fin hη.m)
    (l : Fin (hη.dL k)) (r : Fin (hη.dR k))
    (l' : Fin (hη.dL k')) (r' : Fin (hη.dR k')) :
    Matrix.reindex hη.decompB hη.decompB
        ((hη.U_B : Matrix (Fin d) (Fin d) ℂ) *
          outerInverseContraction C ρ x y *
          (hη.U_B : Matrix (Fin d) (Fin d) ℂ)ᴴ)
        ⟨k, (l, r)⟩ ⟨k', (l', r')⟩ =
      if h : k = k' then
        (hη.p k : ℂ) * bntMarkovLeftFactor C hη x k l (h ▸ l') *
          bntMarkovRightFactor C hη y k r (h ▸ r')
      else 0 :=
  reindex_conj_outerContraction_markov_block
    (fun i j ↦ C x (i, j)) (fun i j ↦ C y (i, j)) hη k k' l r l' r'

/-- The entrywise identity obtained by comparing the quantum-Markov and
basis-of-normal-tensors expressions for the same outer inverse contraction.
The Markov side vanishes unless the two middle-space indices belong to the
same Markov sector.  The basis-of-normal-tensors side vanishes unless the two
inverse tensors select the same normal sector.

Source: arXiv:1606.00608, Appendix C.2, lines 1719--1732. -/
theorem isMPOBlockLeftInverse_bnt_markov_key_formula
    {K : (s : Fin g) → MPOTensor d (dim s)}
    {R : (s : Fin g) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ}
    {ρ : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ}
    {C : Matrix (MPSTensor.BlockEntryIndex dim) (Fin d × Fin d) ℂ}
    (hC : MPSTensor.IsMPOBlockLeftInverse K C)
    (hρ : IsThreeSiteFamilyClosure K R ρ) (hη : EtaStructure ρ)
    (x y : MPSTensor.BlockEntryIndex dim) (k k' : Fin hη.m)
    (l : Fin (hη.dL k)) (r : Fin (hη.dR k))
    (l' : Fin (hη.dL k')) (r' : Fin (hη.dR k')) :
    (if h : k = k' then
        (hη.p k : ℂ) * bntMarkovLeftFactor C hη x k l (h ▸ l') *
          bntMarkovRightFactor C hη y k r (h ▸ r')
      else 0) =
      if h : x.fst = y.fst then
        R x.fst (h.symm ▸ y.snd.snd) x.snd.fst *
          Matrix.reindex hη.decompB hη.decompB
            ((hη.U_B : Matrix (Fin d) (Fin d) ℂ) *
              physicalSlice (K x.fst) x.snd.snd (h.symm ▸ y.snd.fst) *
              (hη.U_B : Matrix (Fin d) (Fin d) ℂ)ᴴ)
            ⟨k, (l, r)⟩ ⟨k', (l', r')⟩
      else 0 := by
  classical
  rw [← outerInverseContraction_markov_block C hη x y k k' l r l' r']
  have hcollapse :
      outerInverseContraction C ρ x y =
        if h : x.fst = y.fst then
          R x.fst (h.symm ▸ y.snd.snd) x.snd.fst •
            physicalSlice (K x.fst) x.snd.snd (h.symm ▸ y.snd.fst)
        else 0 := by
    ext i₂ j₂
    rw [isMPOBlockLeftInverse_outer_inverse_threeSite_collapse hC hρ]
    by_cases hxy : x.fst = y.fst
    · simp [hxy, physicalSlice]
      ring
    · simp [hxy]
  rw [hcollapse]
  by_cases hxy : x.fst = y.fst
  · simp [hxy, smul_eq_mul]
  · simp [hxy]

/-- Distinct Markov sectors give a zero block of every physical slice in a
fixed basis-of-normal-tensors sector, once the nonzero closing entry selected
in the source is fixed.

Source: arXiv:1606.00608, Appendix C.2, equation `Qks`, lines 1730--1735. -/
theorem isMPOBlockLeftInverse_bnt_markov_offdiagonal
    {K : (s : Fin g) → MPOTensor d (dim s)}
    {R : (s : Fin g) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ}
    {ρ : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ}
    {C : Matrix (MPSTensor.BlockEntryIndex dim) (Fin d × Fin d) ℂ}
    (hC : MPSTensor.IsMPOBlockLeftInverse K C)
    (hρ : IsThreeSiteFamilyClosure K R ρ) (hη : EtaStructure ρ)
    (s : Fin g) {α₁ β₃ : Fin (dim s)} (hm : R s β₃ α₁ ≠ 0)
    (β₁ α₃ : Fin (dim s)) {k k' : Fin hη.m} (hkk' : k ≠ k')
    (l : Fin (hη.dL k)) (r : Fin (hη.dR k))
    (l' : Fin (hη.dL k')) (r' : Fin (hη.dR k')) :
    Matrix.reindex hη.decompB hη.decompB
        ((hη.U_B : Matrix (Fin d) (Fin d) ℂ) *
          physicalSlice (K s) β₁ α₃ *
          (hη.U_B : Matrix (Fin d) (Fin d) ℂ)ᴴ)
        ⟨k, (l, r)⟩ ⟨k', (l', r')⟩ = 0 := by
  classical
  have hkey := isMPOBlockLeftInverse_bnt_markov_key_formula hC hρ hη
    (⟨s, α₁, β₁⟩) (⟨s, α₃, β₃⟩) k k' l r l' r'
  simp [hkk'] at hkey
  simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using
    hkey.resolve_left hm

end MPOTensor
