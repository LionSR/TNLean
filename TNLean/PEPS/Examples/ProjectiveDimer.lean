/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BoundaryFusion
public import TNLean.MPS.Examples.Dimer.VacuumDimerFusion
import TNLean.MPS.CanonicalForm.PhysicalReindex
import TNLean.MPS.Tensor.Words.LetterSpan
import TNLean.MPS.Transfer.Scaling
import TNLean.MPS.ParentHamiltonian.Commuting.SectorGraph.BeigiLoopBNTIdentification

/-!
# Exact and projective boundary tests for the dimer

The vacuum plus dimer cannot occur even horizontally. Without the
vacuum, an oblique insertion implements both local PEPS equations.
The row boundary is fixed only projectively. Its active local tensor
is exactly the length-dependent dimer, in permuted bond coordinates.

The example concerns the Gram boundary in arXiv:1606.00608, Section 4.2.
Its periodic physical state is a product.

## References

* Cirac, Pérez-García, Schuch and Verstraete, arXiv:1606.00608v4, Section 4.2.
-/

@[expose] public section

open Matrix MPOTensor
open scoped Matrix Kronecker ComplexOrder

namespace TNLean.PEPS

/-- No normalized horizontal blocking equation realizes even two consecutive
normalized rings of the five-state example, starting at any width at least two. -/
theorem IsPEPSBoundaryRFP.not_vacuumDimer {Dh d m : ℕ}
    {T : Fin Dh → Fin Dh → Fin 5 → Fin 5 → Fin d → ℂ}
    {U : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ}
    {V : Matrix (Fin d × Fin d) (Fin d) ℂ} {B : Matrix (Fin 5) (Fin 5) ℂ}
    (h : IsPEPSBoundaryRFP T U V B) (hm : 0 < m)
    (h₁ : normalizedMPO VacuumDimer.tensor (m + 1) =
      normalizedMPO (localBoundaryMPOTensor T) (m + 1))
    (h₂ : normalizedMPO VacuumDimer.tensor (m + 2) =
      normalizedMPO (localBoundaryMPOTensor T) (m + 2)) : False := by
  have hs := h.vertical_equality_of_consecutive VacuumDimer.horizontal.isCanonicalForm
    VacuumDimer.isRFPViaTS (by rw [VacuumDimer.trace_mpo one_pos]; norm_num) hm h₁ h₂
    (.inr ⟨_, VacuumDimer.weightNormalized⟩)
  apply VacuumDimer.not_lengthIndependent VacuumDimer.presentation
  intro L hL a b c
  have hc {n} (hn : 0 < n) := VacuumDimer.presentation.coeff_copy_of_vertical_equality
    VacuumDimer.horizontal.isCanonicalForm VacuumDimer.isMPDO hs
    VacuumDimer.vertical_weightNormalized.1 hn
  rw [hc hL, hc one_pos]

namespace ProjectiveDimer

noncomputable section

/-- Embed the bit labels in the first two qutrit levels. -/
def bit (x : Fin 2) : Fin 3 := x.castSucc

/-- A covector dual to the two active kets, with a common third component. -/
def cov (x : Fin 2) (b : Fin 3) : ℂ :=
  if b = bit x then 1 else if b = 2 then ↑(Real.sqrt 3) else 0

private theorem cov_bit (x y : Fin 2) : cov x (bit y) = if x = y then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> norm_num [cov, bit]

/-- The local amplitude has squared modulus `1/32`. -/
def amp : ℂ := ↑(Real.sqrt (1 / 32))

theorem amp_sq : amp * star amp = 1 / 32 := by
  rw [amp, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  norm_num

private theorem cov_inner (x y : Fin 2) :
    ∑ b, cov x b * star (cov y b) = if x = y then 4 else 3 := by
  have h : (↑(Real.sqrt 3) : ℂ) * ↑(Real.sqrt 3) = 3 := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  fin_cases x <;> fin_cases y <;>
    norm_num [Fin.sum_univ_three, cov, bit, Complex.star_def, h]

/-- Qutrit-pair coordinates for the vertical bond. -/
abbrev pack : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv

/-- The physical qubit is always zero. The two vertical qutrits are
the left and right ends of independent virtual bonds. -/
def site (l r : Fin 2) (u b : Fin 9) (s : Fin 2) : ℂ :=
  if s = 0 ∧ u = pack (bit l, bit r) then
    amp * cov l (pack.symm b).1 * cov r (pack.symm b).2 else 0

/-- Horizontal insert, obtained by closing the two horizontal legs. -/
def insertH : Matrix (Fin 9) (Fin 9) ℂ := Matrix.of fun u b ↦ ∑ i, site i i u b 0

/-- The radial insert. -/
def insertR : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 amp

/-- Copy isometry on the physical qubit. -/
def copy : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun x y ↦ if x = (y, y) then 1 else 0

private theorem copy_iso : copyᴴ * copy = 1 := by
  ext x y
  simp [Matrix.mul_apply, copy, Matrix.one_apply, eq_comm]

/-- On output indices read off the two input pairs, retaining the
outside pair and detaching the inside pair. -/
def regroup : Equiv.Perm (Fin 9 × Fin 9) where
  toFun x := (pack ((pack.symm x.1).1, (pack.symm x.2).1),
    pack ((pack.symm x.2).2, (pack.symm x.1).2))
  invFun x := (pack ((pack.symm x.1).1, (pack.symm x.2).2),
    pack ((pack.symm x.1).2, (pack.symm x.2).1))
  left_inv := by intro x; simp
  right_inv := by intro x; simp

/-- The radial change of basis is a controlled bit flip. -/
def cnot : Equiv.Perm (Fin 2 × Fin 2) where
  toFun x := (x.1, x.2 - x.1)
  invFun x := (x.1, x.2 + x.1)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

/-- Read input `e x` at output `x`. -/
def gate {α : Type} [DecidableEq α] (e : Equiv.Perm α) : Matrix α α ℂ :=
  Matrix.of fun x y ↦ if y = e x then 1 else 0

theorem gate_unitary {α : Type} [Fintype α] [DecidableEq α] (e : Equiv.Perm α) :
    (gate e)ᴴ * gate e = 1 := by
  ext x y
  rw [Matrix.mul_apply, ← e.symm.sum_comp]
  simp [gate, Matrix.one_apply]

private theorem gate_eval {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (e : Equiv.Perm (α × α)) (x y : α × α) (F G : α → α → β → ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, gate e x (i, j) * F i k m * G j l m * (gate e)ᴴ (k, l) y =
      ∑ m, F (e x).1 (e y).1 m * G (e x).2 (e y).2 m := by
  have he (a b : α) (v : α × α) : (a, b) = v ↔ a = v.1 ∧ b = v.2 := by simp [Prod.ext_iff]
  simp [gate, he, ite_and, mul_ite, ite_mul]

private theorem site_copy (l r : Fin 2) (u b : Fin 9) (s t : Fin 2) :
    ∑ x, copy (s, t) x * site l r u b x =
      if s = 0 ∧ t = 0 then site l r u b 0 else 0 := by
  fin_cases s <;> fin_cases t <;> simp [Fin.sum_univ_two, copy, site]

/-- Horizontal two-site blocking, before normalizing the insert. -/
theorem horizontal : IsPEPSHorizontalBlocking site (gate regroup) copy insertH := by
  refine ⟨gate_unitary _, copy_iso, ?_⟩
  intro l r u v b c s t
  rw [gate_eval regroup (u, v) (b, c) (fun i j m ↦ site l m i j s)
    (fun i j m ↦ site m r i j t), site_copy]
  obtain ⟨⟨a, d⟩, rfl⟩ := pack.surjective u
  obtain ⟨⟨e, f⟩, rfl⟩ := pack.surjective v
  simp only [insertH, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [regroup, site, ite_and, ite_mul, mul_ite]
  split_ifs <;> simp_all
  ring

private theorem site_mul (l r l' r' : Fin 2) (u b : Fin 9) (s t : Fin 2) :
    ∑ m, site l r u m s * site l' r' m b t =
      (∑ x, copy (s, t) x * site l r u b x) *
        (if l = l' ∧ r = r' then amp else 0) := by
  rw [site_copy, Finset.sum_eq_single_of_mem (pack (bit l', bit r')) (Finset.mem_univ _)
    (fun i _ hi ↦ by simp [site, hi])]
  by_cases hl : l = l'
  · subst l'
    by_cases hr : r = r'
    · subst r'
      simp [site, cov_bit, ite_and, ite_mul, mul_ite]
      split_ifs <;> ring
    · simp [site, cov_bit, hr]
  · simp [site, cov_bit, hl]

/-- The second local equation holds exactly with an unnormalized radial
insert. Its trace powers determine the row eigenvalues. -/
theorem radial (l i r j : Fin 2) (u b : Fin 9) (s t : Fin 2) :
    ∑ l', ∑ i', ∑ r', ∑ j', ∑ m,
      gate cnot (l, i) (l', i') * site l' r' u m s * site i' j' m b t *
        (gate cnot)ᴴ (r', j') (r, j) =
      (∑ x, copy (s, t) x * site l r u b x) * insertR i j := by
  rw [gate_eval cnot (l, i) (r, j) (fun x y m ↦ site x y u m s)
    (fun x y m ↦ site x y m b t), site_mul]
  change _ * (if l = i - l ∧ r = j - r then amp else 0) = _
  have he (a b : Fin 2) : a = b - a ↔ b = 0 := by decide +revert
  simp only [insertR, Matrix.single_apply, he, eq_comm]
  rfl

/-- The one-column Gram insert has rank two on the diagonal qutrit pairs.
The two-site Gram contraction below also records all open horizontal indices. -/
theorem gram (l l' r r' : Fin 2) (u v : Fin 9) :
    localBoundaryMPOTensor site (u, v) (finProdFinEquiv (l, l')) (finProdFinEquiv (r, r')) =
      if u = pack (bit l, bit r) ∧ v = pack (bit l', bit r') then
        1 / 32 * (if l = l' then 4 else 3) * (if r = r' then 4 else 3)
      else 0 := by
  rw [localBoundaryMPOTensor_finProdFinEquiv_apply, Fin.sum_univ_two]
  by_cases hl : u = pack (bit l, bit r)
  · subst u
    by_cases hr : v = pack (bit l', bit r')
    · subst v
      rw [← pack.sum_comp, Fintype.sum_prod_type]
      simp only [site, and_self, ite_true, Equiv.symm_apply_apply, one_ne_zero, false_and,
        ite_false, zero_mul, Finset.sum_const_zero, add_zero, map_mul, ← Complex.star_def]
      rw [← cov_inner, ← cov_inner, ← amp_sq]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp [site, hr]
  · simp [site, hl]

private theorem insert_entry (u v : Fin 9) :
    (insertH * insertHᴴ) u v =
      ∑ l : Fin 2, ∑ r : Fin 2, localBoundaryMPOTensor site (u, v)
        (finProdFinEquiv (l, r)) (finProdFinEquiv (l, r)) := by
  rw [Matrix.mul_apply]
  simp only [insertH, Matrix.of_apply, Matrix.conjTranspose_apply,
    localBoundaryMPOTensor_finProdFinEquiv_apply, Fin.sum_univ_two,
    Complex.star_def]
  simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib]
  simp [site]
  ac_rfl

private theorem trace_insert : (insertH * insertHᴴ).trace = 1 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, insert_entry, gram, Fin.sum_univ_two, Finset.sum_add_distrib]
  have hn : pack (bit 0, bit 0) ≠ pack (bit 1, bit 1) := by decide
  norm_num [ite_and, hn, Ne.symm hn]

/-- A genuine horizontal PEPS fixed point with normalized insertion. -/
theorem boundaryRFP : IsPEPSBoundaryRFP site (gate regroup) copy insertH :=
  ⟨horizontal, trace_insert⟩

theorem site_ne : site ≠ 0 := by
  intro h
  have hzero : insertH = 0 := by ext; simp [insertH, h]
  have ht := trace_insert
  simp [hzero] at ht

/-- The periodic row transfer is projectively fixed with eigenvalue
`(1/32)^N` at every positive width. -/
theorem row_eigen {N : ℕ} (hn : 0 < N) :
    rowTransferOperator site N (mpo (localBoundaryMPOTensor site) N) =
      ((1 / 32 : ℂ) ^ N) • mpo (localBoundaryMPOTensor site) N := by
  rw [rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul site _ _ _ (gate_unitary _)
    copy_iso radial]
  have hp : insertR ^ N = Matrix.single 0 0 (amp ^ N) := by
    induction N, hn using Nat.le_induction with
    | base => rw [pow_one, pow_one]; rfl
    | succ n _ ih =>
      rw [pow_succ, ih, insertR, Matrix.single_mul_single_same, pow_succ]
  rw [hp, Matrix.trace_single_eq_same, ← Complex.mul_conj, map_pow, ← mul_pow,
    ← Complex.star_def, amp_sq]

/-- The exact radial fixed point condition fails already at width one. -/
theorem not_fixed :
    ¬ IsRowTransferFixedPoint site 1 (mpo (localBoundaryMPOTensor site) 1) := by
  intro he
  rw [IsRowTransferFixedPoint, row_eigen one_pos, pow_one] at he
  have h := smul_left_injective ℂ (boundaryRFP.mpo_localBoundaryMPOTensor_ne_zero site_ne one_pos)
    (he.trans (one_smul ℂ _).symm)
  norm_num at h

open RescalingStableLengthDependentRFP

/-- The bond in the existing dimer example lists diagonal pairs first. -/
def bond : Equiv.Perm (Fin 4) where
  toFun a := finProdFinEquiv (aRow a, aCol a)
  invFun a := ![0, 2, 3, 1] a
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The two active levels of each qutrit. -/
def active (a : Fin 4) : Fin 9 :=
  pack (bit (Fin.twoProdEquiv.symm a).1, bit (Fin.twoProdEquiv.symm a).2)

theorem active_injective : Function.Injective active := by
  intro a b he
  have h := pack.injective he
  apply Fin.twoProdEquiv.symm.injective
  simpa only [Prod.mk.injEq, bit, Fin.castSucc_inj, ← Prod.ext_iff] using h

/-- Vertical support embedding. -/
def embed : Matrix (Fin 9) (Fin 4) ℂ := Matrix.of fun i j ↦ if i = active j then 1 else 0

theorem embed_isometry : embedᴴ * embed = 1 := by
  ext a b
  simp [Matrix.mul_apply, embed, Matrix.one_apply, active_injective.eq_iff, eq_comm]

private theorem embed_single (i j : Fin 4) :
    embed * Matrix.single i j (1 : ℂ) * embedᴴ = Matrix.single (active i) (active j) 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk ↦ by
    simp [Matrix.mul_apply, Ne.symm hk])]
  simp [Matrix.mul_single_apply_same, Matrix.single_apply, embed, ite_and, eq_comm]
  split_ifs <;> rfl

private theorem sv (i : Fin 4) :
    sVal i = (if aRow i = aCol i then 4 else 3) / 5 := by
  fin_cases i <;> rfl

/-- On its entire support the actual Gram tensor is the dimer of
`RescalingStableExplicitVerticalBNT`, up to the bond permutation. -/
theorem vertical_letter (a b : Fin 4) :
    verticalTensor (localBoundaryMPOTensor site) (bond a, bond b) =
      embed * verticalTensor R (a, b) * embedᴴ := by
  rw [verticalTensor_R_eq_smul_verticalComponent, Pi.smul_apply, verticalComponent_apply,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, embed_single]
  ext u v
  change localBoundaryMPOTensor site (u, v) (finProdFinEquiv (aRow a, aCol a))
    (finProdFinEquiv (aRow b, aCol b)) = _
  rw [gram]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, active, Equiv.symm_apply_apply,
    sv, eq_comm (a := u), eq_comm (a := v)]
  split_ifs <;> ring

/-- The normal vertical block, in the PEPS bond order. -/
def block : MPOTensor 4 4 := MPOTensor.reindexPhysical bond.symm verticalComponent

theorem block_normal : block.IsNormalTensor :=
  verticalComponent_isNormalTensor.reindexPhysical (Equiv.prodCongr bond.symm bond.symm)

/-- Explicit BNT presentation of the nine-level Gram tensor, including
the zero complement in the physical space. -/
def presentation : BNTAlgebraTensorClause (localBoundaryMPOTensor site) where
  toCPSVVerticalDecomposition := CPSVVerticalDecomposition.ofNormalTensor block_normal
    (ω := 25 / 32) (by norm_num) embed embed_isometry (by
      rintro ⟨a, b⟩
      obtain ⟨i, rfl⟩ := bond.surjective a
      obtain ⟨j, rfl⟩ := bond.surjective b
      rw [vertical_letter, verticalTensor_R_eq_smul_verticalComponent, Pi.smul_apply]
      simp [block, MPOTensor.reindexPhysical])
  coeffs := oneLabelCoeffs
  algebraClause := by
    refine ⟨oneLabelChiTracePowerForm, ?_, R_oneLabelAlgebraClause.idempotent⟩
    intro L hL i j
    have h : mpo verticalComponent L * mpo verticalComponent L =
        ∑ k, oneLabelCoeffs.coeff L i j k • mpo verticalComponent L :=
      R_oneLabelAlgebraClause.sameLengthProduct L hL i j
    change mpo block L * mpo block L = ∑ k, oneLabelCoeffs.coeff L i j k • mpo block L
    rw [Fintype.sum_unique] at h ⊢
    rw [block, mpo_reindexPhysical, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      h, submatrix_smul]
    rfl

/-- An actual tensor-attached vertical coefficient with two distinct roots. -/
theorem coeff (L : ℕ) : presentation.coeffs.coeff L (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) =
    1 + (7 / 25 : ℂ) ^ L := by
  change oneLabelCoeffs.coeff L 0 0 0 = _
  rw [oneLabelCoeffs_coeff]
  norm_num [lambda]

/-- The horizontal letters span every matrix unit, including entangled
off-diagonal sectors. -/
theorem injective : Kraus.IsInjective (localBoundaryMPOTensor site) := by
  apply MPSTensor.isInjective_of_letter_eq_smul_single
  intro x y
  obtain ⟨a, rfl⟩ := bond.surjective x
  obtain ⟨b, rfl⟩ := bond.surjective y
  let i := Fin.twoProdEquiv (aRow a, aRow b)
  let j := Fin.twoProdEquiv (aCol a, aCol b)
  refine ⟨(active i, active j), _, mul_ne_zero
    (mul_ne_zero (by norm_num : (25 / 32 : ℂ) ≠ 0) (sVal_ne_zero a)) (sVal_ne_zero b), ?_⟩
  ext x y
  obtain ⟨c, rfl⟩ := bond.surjective x
  obtain ⟨d, rfl⟩ := bond.surjective y
  have he := congrFun₂ (vertical_letter c d) (active i) (active j)
  rw [verticalTensor_apply] at he
  rw [he]
  have hp : (embed * verticalTensor R (c, d) * embedᴴ) (active i) (active j) = R (i, j) c d := by
    simp [Matrix.mul_apply, embed, active_injective.eq_iff]
  rw [hp, show R (i, j) = _ from R_eq_single a b]
  simp [Matrix.single_apply]

theorem purity : ((insertH * insertHᴴ) * (insertH * insertHᴴ)).trace = 337 / 512 := by
  have hn : pack (bit 0, bit 0) ≠ pack (bit 1, bit 1) := by decide
  change ∑ i, ∑ j, (insertH * insertHᴴ) i j * (insertH * insertHᴴ) j i = _
  simp only [insert_entry, gram, Fin.sum_univ_two,
    add_mul, mul_add, Finset.sum_add_distrib]
  norm_num [ite_and, ite_mul, mul_ite, hn, Ne.symm hn]

/-- The unpadded horizontal weight still normalizes the actual boundary. -/
theorem canonical : (localBoundaryMPOTensor site).IsCanonicalForm := by
  let M := localBoundaryMPOTensor site
  let w := (weight : ℂ)
  let T := fun i ↦ w⁻¹ • M i
  have hw : w ≠ 0 := Complex.ofReal_ne_zero.mpr weight_ne
  have hp : Kraus.mapLM M ^ 2 = w ^ 2 • Kraus.mapLM M := by
    have he := transfer_square_of_insertion horizontal.unitary
      (conj_physClose2_localBoundaryMPOTensor_eq_kronecker horizontal)
    rw [(Matrix.posSemidef_self_mul_conjTranspose insertH).isHermitian.eq,
      purity, ← weight_sq_C] at he
    exact he
  have hr : MPSTensor.IsTransferIdempotent T := by
    have hh : Kraus.mapLM T = (w ^ 2)⁻¹ • Kraus.mapLM M := by
      apply LinearMap.ext
      intro X
      rw [LinearMap.smul_apply, MPSTensor.transferMap_smul, map_inv₀]
      simp [w, sq]
    rw [MPSTensor.IsTransferIdempotent, IsIdempotentElem, hh,
      smul_mul_smul_comm, ← sq (Kraus.mapLM M), hp, smul_smul, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hw), mul_one]
  have hn := MPSTensor.isNormalTensor_of_isNormal_isTransferIdempotent T
    (injective.smul (inv_ne_zero hw)).isNormal hr
  have he : M = MPTensor.toTensorFromBlocks (fun _ : Fin 1 ↦ w) (fun _ ↦ T) := by
    let e : (Σ _ : Fin 1, Fin 4) ≃ Fin 4 := finSigmaFinEquiv
    have hf (i) : e.symm i = ⟨0, i⟩ := by
      apply e.injective
      rw [e.apply_symm_apply]
      fin_cases i <;> rfl
    funext v
    ext a b
    change M v a b = Matrix.blockDiagonal' (fun _ : Fin 1 ↦ w • T v) (e.symm a) (e.symm b)
    rw [hf, hf, Matrix.blockDiagonal'_apply_eq]
    simp [T, hw]
  change M.IsCanonicalForm
  rw [he]
  exact (MPTensor.CanonicalFormData.ofBlocks (fun _ ↦ by decide) _ (fun _ ↦ hw)
    (fun _ ↦ T) (fun _ ↦ hn)).isCanonicalForm

/-- The coefficient cannot be flattened by changing the BNT, blocking
any positive number of physical sites, restricting to an arithmetic
progression of heights, or choosing any fixed nonzero representative scales. -/
theorem blocked_rescaled_hankel {m : ℕ} (hm : 0 < m)
    (K : BNTAlgebraTensorClause ((localBoundaryMPOTensor site).blockOp m)) :
    ∃ a, ∀ s : Fin K.labelCount → ℂ, (∀ i, s i ≠ 0) → ∀ n r : ℕ, 0 < n → 0 < r →
      ((K.coeffs.rescale s).coeff (n + r) a a a) ^ 2 ≠
        (K.coeffs.rescale s).coeff n a a a * (K.coeffs.rescale s).coeff (n + r + r) a a a := by
  obtain ⟨e, he⟩ := (localBoundaryMPOTensor_isRFPViaTS boundaryRFP).coeff_eq_blockOp
    m hm presentation K
  obtain ⟨a, ha⟩ := e.surjective (0 : Fin 1)
  refine ⟨a, fun s hs n r hn hr ↦ ?_⟩
  simp only [BNTLabelCoefficientFamily.rescale_coeff]
  refine VacuumDimer.hankel_rescale (f := fun L ↦ K.coeffs.coeff L a a a)
    (div_ne_zero (mul_ne_zero (hs a) (hs a)) (hs a)) ?_
  rw [he n hn, he (n + r) (by omega), he (n + r + r) (by omega), ha, coeff, coeff, coeff]
  simpa only [lambda, Complex.ofReal_div, Complex.ofReal_ofNat] using
    (VacuumDimer.strict_hankel (n := n) hr).ne

end
end ProjectiveDimer
end TNLean.PEPS
