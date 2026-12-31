/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.LocalizedEnds
import QICLean.Channel.Irreducible.SpectralRadius
import QICLean.Channel.KrausMap.KrausMap

/-!
# Broken and two-sided zippers for periodic MPO fusion

We take the first bond coordinate as the row of each letter. Thus `R` is at
the right of a word and `L` at the left. A word of length at least `k` is a
blocked site. The tensors work simultaneously for all larger blocks.

* `IsZipperEnd` gives both Gram equations at one end. The target fixed points
  are outputs. Their normalization makes all four proportionality factors one.
* `ZipperPair` records (V.2), (V.4), (V.5) and (V.6).
* `HasZippers` includes the simultaneous completeness equation (V.3).

## References

Inamura, arXiv:2602.12053v3, Definitions V.1–V.3 and Outlook Question 1.
-/

@[expose] public section

open MPTensor MPSTensor Matrix
open scoped Matrix ComplexOrder

namespace MPOTensor

variable {d D r k : ℕ} {A : MPOTensor d D} {C : MPOTensor d r}
  {X Y : Matrix (Fin D) (Fin D) ℂ}

/-- The two identities at one end in Inamura (V.5) and (V.6). Apply the same definition
to the reflected adjoints with `Rᴴ` to obtain the other end. The fixed point is for
the original channel, before blocking. -/
structure IsZipperEnd (A : MPOTensor d D) (C : MPOTensor d r)
    (X : Matrix (Fin D) (Fin D) ℂ) (Z : Matrix (Fin r) (Fin r) ℂ)
    (L : Matrix (Fin r) (Fin D) ℂ) (k : ℕ) : Prop where
  pos : Z.PosDef
  fixed : ∑ p, C p * Z * (C p)ᴴ = (d : ℂ) • Z
  direct : ∀ w : List (Fin d × Fin d), k ≤ w.length →
    L * wordMap (gramEnd A) w X * Lᴴ = wordMap (gramEnd C) w Z
  adjoint : ∀ w : List (Fin d × Fin d), k ≤ w.length →
    conjMat L * wordMap (gramEnd (physicalAdjointTensor A)) w (conjMat X) * (conjMat L)ᴴ =
      wordMap (gramEnd (physicalAdjointTensor C)) w (conjMat Z)

/-- The fusion and splitting tensors for one occurrence of a label, with the
two transported forms. The broken zipper uses one spectator block. -/
structure ZipperPair (A : MPOTensor d D) (C : MPOTensor d r)
    (X Y : Matrix (Fin D) (Fin D) ℂ) (k : ℕ) where
  /-- Tensor at the left of the word. -/
  L : Matrix (Fin r) (Fin D) ℂ
  /-- Tensor at the right of the word. -/
  R : Matrix (Fin D) (Fin r) ℂ
  /-- Right fixed point of the target. -/
  rightForm : Matrix (Fin r) (Fin r) ℂ
  /-- Left fixed point of the target. -/
  leftForm : Matrix (Fin r) (Fin r) ℂ
  reduction : IsReduction A C L R
  push : ∀ u v : List (Fin d × Fin d), k ≤ u.length →
    Kraus.evalWord A u * Kraus.evalWord A v * R =
      Kraus.evalWord A u * R * Kraus.evalWord C v
  pull : ∀ u v : List (Fin d × Fin d), k ≤ v.length →
    L * Kraus.evalWord A u * Kraus.evalWord A v =
      Kraus.evalWord C u * L * Kraus.evalWord A v
  right : IsZipperEnd A C X rightForm L k
  left : IsZipperEnd (daggerTensor A) (daggerTensor C) Y leftForm Rᴴ k

variable {ι : Type*} {dim : ι → ℕ}

/-- Simultaneous solution of Inamura (V.2)–(V.6). The sum in (V.3) runs over
occurrences, so the same target may appear more than once. -/
def HasZippers (A : MPOTensor d D) (Z : ∀ i : ι, MPOTensor d (dim i))
    (S : Finset ι) (X Y : Matrix (Fin D) (Fin D) ℂ) (k : ℕ) : Prop :=
  ∃ F : ∀ i : S, ZipperPair A (Z i.val) X Y k,
    (∀ i j : S, i ≠ j → (F i).L * (F j).R = 0) ∧
    ∀ u v : List (Fin d × Fin d), k ≤ u.length → k ≤ v.length →
      Kraus.evalWord A u * (∑ i : S, (F i).R * (F i).L) * Kraus.evalWord A v =
        Kraus.evalWord A u * Kraus.evalWord A v

/-- Replace a boundary by its average inside a long string, then pull through.
For the opposite physical orientation, averaging commutes with conjugation. -/
theorem PullsThrough.isZipperEnd [NeZero d] {L : Matrix (Fin r) (Fin D) ℂ}
    (hX : X.PosDef) (h₁ : IsStableAt (gramEnd A) X k)
    (h₂ : IsStableAt (gramEnd (physicalAdjointTensor A)) (conjMat X) k)
    (h : PullsThrough A C ((siteAverage A ^ k) X) L)
    (hp : (L * ((siteAverage A ^ k) X) * Lᴴ).PosDef) :
    IsZipperEnd A C X (L * ((siteAverage A ^ k) X) * Lᴴ) L k := by
  have hx := (posSemidef_siteAverage_pow A hX.posSemidef k).isHermitian
  refine ⟨hp, h.fixed hx ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [← sum_gramEnd]
    exact (h₁.fixed k le_rfl).1
  · rw [← (h₁.fixed k le_rfl).2 w hw]
    exact h.gram hx w
  · have hx' := (posSemidef_siteAverage_pow (physicalAdjointTensor A)
      hX.conjMat.posSemidef k).isHermitian
    have ha := h.adjoint
    rw [conjMat_siteAverage_pow] at ha
    rw [← (h₂.fixed k le_rfl).2 w hw, conjMat_mul, conjMat_mul, conjMat_conjTranspose,
      conjMat_siteAverage_pow]
    exact ha.gram hx' w

/-- Lift one summand of the faithful quotient to the original bond. -/
private theorem exists_pair [NeZero d] {s : ℕ} (h : HasStableEnds A X Y k)
    (P : StationaryCut A ((siteAverage A ^ k) X) ((siteAverage (daggerTensor A) ^ k) Y) s)
    (L : Matrix (Fin r) (Fin s) ℂ) (R : Matrix (Fin s) (Fin r) ℂ)
    (hLR : L * R = 1) (hL : ∀ p, L * P.C p = C p * L)
    (hR : ∀ p, P.C p * R = R * C p) :
    ∃ Q : ZipperPair A C X Y k, Q.L = L * P.L ∧ Q.R = P.R * R := by
  let X' := (siteAverage A ^ k) X
  let Y' := (siteAverage (daggerTensor A) ^ k) Y
  have hsup := isSupportedAfter_siteAverage h.posX h.posY A k
  have hi := Kraus.evalWord_intertwine C P.C L (fun p => (hL p).symm)
  have hj := Kraus.evalWord_intertwine P.C C R hR
  have hpull : PullsThrough A C X' (L * P.L) := by
    intro w
    rw [← Matrix.mul_assoc (Kraus.evalWord C w), hi]
    simpa only [Matrix.mul_assoc] using congrArg (L * ·) (P.pull w)
  have hpush (w) : Y' * Kraus.evalWord A w * (P.R * R) =
      Y' * (P.R * R) * Kraus.evalWord C w := by
    simpa only [Matrix.mul_assoc, hj] using congrArg (· * R) (P.push w)
  have hpd₁ : (L * P.L * X' * (L * P.L)ᴴ).PosDef := by
    have hiL : Function.Injective (fun v => v ᵥ* L) := fun _ _ he => by
      simpa only [Matrix.vecMul_vecMul, hLR, Matrix.vecMul_one] using congrArg (· ᵥ* R) he
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using
      P.faithful.mul_mul_conjTranspose_same (B := L) hiL
  have hpd₂ : ((P.R * R)ᴴ * Y' * ((P.R * R)ᴴ)ᴴ).PosDef := by
    have hiR : Function.Injective R.mulVec := fun _ _ he => by
      simpa only [Matrix.mulVec_mulVec, hLR, Matrix.one_mulVec] using congrArg (L *ᵥ ·) he
    have hp : (P.Rᴴ * Y' * P.R).PosDef := by rw [← P.dual, P.left_inv]; exact PosDef.one
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
      hp.conjTranspose_mul_mul_same (B := R) hiR
  have hy := (posSemidef_siteAverage_pow (daggerTensor A) h.posY.posSemidef k).isHermitian
  have h₁ := hpull.isZipperEnd h.posX h.left h.left' hpd₁
  have h₂ := (PullsThrough.dagger hy hpush).isZipperEnd h.posY h.right
    (by rw [← daggerTensor_physicalAdjointTensor]; exact h.right') hpd₂
  refine ⟨⟨L * P.L, P.R * R, _, _, ⟨?_, ?_⟩, ?_, ?_, h₁, h₂⟩, rfl, rfl⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P.L, P.left_inv, Matrix.one_mul, hLR]
  · intro w
    rw [Matrix.mul_assoc L, Matrix.mul_assoc L, ← Matrix.mul_assoc (P.L * _),
      P.reduction, ← Matrix.mul_assoc, ← hi, Matrix.mul_assoc, hLR, Matrix.mul_one]
  · intro u v hu
    have h₃ := hsup.right (Kraus.evalWord A v * (P.R * R) - P.R * R * Kraus.evalWord C v)
      (by rw [Matrix.mul_sub, sub_eq_zero]; simpa only [Matrix.mul_assoc] using hpush v) u hu
    simpa only [Matrix.mul_sub, sub_eq_zero, Matrix.mul_assoc] using h₃
  · intro u v hv
    have h₃ := hsup.left (L * P.L * Kraus.evalWord A u - Kraus.evalWord C u * (L * P.L))
      (by rw [Matrix.sub_mul, sub_eq_zero]; exact hpull u) v hv
    rwa [Matrix.sub_mul, sub_eq_zero] at h₃

/-- Arbitrary stacks with stable ends admit simultaneous two-sided zippers. Only the
specified targets need be irreducible and nonzero. The trace premise is solely about
periodic strings, with no open-bond or semisimplicity condition on the input. -/
theorem HasStableEnds.hasZippers [NeZero d] (h : HasStableEnds A X Y k)
    (S : Finset ι) (Z : ∀ i : ι, MPOTensor d (dim i))
    (hZ : ∀ i ∈ S, IsAdmissible (Z i))
    (htr : ∀ w : List (Fin d × Fin d), w ≠ [] →
      (Kraus.evalWord A w).trace = ∑ i ∈ S, (Kraus.evalWord (Z i) w).trace) :
    HasZippers A Z S X Y k := by
  classical
  let X' := (siteAverage A ^ k) X
  let Y' := (siteAverage (daggerTensor A) ^ k) Y
  have hX := posSemidef_siteAverage_pow A h.posX.posSemidef k
  have hY := posSemidef_siteAverage_pow (daggerTensor A) h.posY.posSemidef k
  have hAX : ∑ p, A p * X' * (A p)ᴴ = (d : ℂ) • X' := by
    rw [← sum_gramEnd]
    exact (h.left.fixed k le_rfl).1
  have hAY : ∑ p, (A p)ᴴ * Y' * A p = (d : ℂ) • Y' := by
    rw [← sum_gramEnd_daggerTensor]
    exact (h.right.fixed k le_rfl).1
  have hsup := isSupportedAfter_siteAverage h.posX h.posY A k
  obtain ⟨s, ⟨P⟩⟩ := exists_stationaryCut hX hY hAX hAY
  obtain ⟨F, hF, hsum⟩ := P.exists_split hsup hY.isHermitian hX.isHermitian hAX hAY
    S Z hZ htr
  choose Q hL hR using fun i : S =>
    exists_pair (C := Z i.val) h P (F.left i) (F.right i) (F.left_mul_right_self i)
      (fun p => F.left_mul_eq_mul_left hF p i) (fun p => F.mul_right_eq_right_mul hF p i)
  refine ⟨Q, ?_, ?_⟩
  · intro i j hij
    rw [hL, hR, Matrix.mul_assoc, ← Matrix.mul_assoc P.L, P.left_inv,
      Matrix.one_mul, F.left_mul_right_of_ne hij]
  · intro u v hu hv
    have he : ∑ i : S, (Q i).R * (Q i).L = P.R * P.L := by
      calc
        _ = P.R * (∑ i, F.right i * F.left i) * P.L := by
          simp only [hR, hL, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
        _ = _ := by rw [hsum, Matrix.mul_one]
    rw [he]
    exact P.between hsup u v hu hv


variable {D' : ℕ} {B : MPOTensor d D'} {U V : Matrix (Fin D') (Fin D') ℂ}

/-- Periodic fusion and localized ends suffice, even for irreducible channels
of nontrivial period. -/
theorem HasFixedEnds.hasZippers_mul [NeZero d] (hA : HasFixedEnds A X Y k)
    (hB : HasFixedEnds B U V k) (S : Finset ι) (Z : ∀ i : ι, MPOTensor d (dim i))
    (hZ : ∀ i ∈ S, IsAdmissible (Z i))
    (hf : ∀ n, 0 < n → mpo A n * mpo B n = ∑ i ∈ S, mpo (Z i) n) :
    HasZippers (MPOTensor.mulTensor A B) Z S (productBoundary X U) (productBoundary Y V) k := by
  apply (hA.mulTensor hB).hasZippers S Z hZ
  intro w hw
  simp only [trace_kraus_evalWord, mpo_mulTensor, hf _ (List.length_pos_iff.mpr hw),
    Matrix.sum_apply]

/-- Inamura, arXiv:2602.12053v3, Outlook Question 1. The four local equations
of Definition IV.1 and the fixed points of (IV.6) give both zipper conditions
simultaneously for all channels of (V.1) on one site and every larger block.
Neither injectivity of the inputs nor a multiplicity restriction is needed. -/
theorem exists_zippers_of_periodic_fusion [NeZero d]
    (hA : HasTopologicalEnds A X Y) (hB : HasTopologicalEnds B U V)
    (S : Finset ι) (Z : ∀ i : ι, MPOTensor d (dim i))
    (hZ : ∀ i ∈ S, Kraus.IsInjective (Z i)) (hdim : ∀ i ∈ S, 0 < dim i)
    (hf : ∀ n, 0 < n → mpo A n * mpo B n = ∑ i ∈ S, mpo (Z i) n) :
    HasZippers (MPOTensor.mulTensor A B) Z S (productBoundary X U) (productBoundary Y V) 1 :=
  hA.fixed.hasZippers_mul hB.fixed S Z
    (fun i hi => .of_isNormal (hZ i hi).isNormal (hdim i hi)) hf

/-- A long-string compression preserves the range beyond which each additional
physical site acts by the identity. -/
private theorem local_of_compression {L : Matrix (Fin r) (Fin D) ℂ}
    {Z : Matrix (Fin r) (Fin r) ℂ} (h : IsLocalizedAt (gramEnd A) X k)
    (he : ∀ w : List (Fin d × Fin d), k ≤ w.length →
      L * wordMap (gramEnd A) w X * Lᴴ = wordMap (gramEnd C) w Z) :
    IsLocalizedAt (gramEnd C) Z k := by
  intro w v hw
  rw [← he _ (by rw [List.length_append]; lia), ← he _ hw, h w v hw]
  split <;> simp

/-- Every channel inherits all four localized strings, with the same bound. -/
theorem ZipperPair.fixedEnds {l : ℕ} (F : ZipperPair A C X Y k)
    (h : HasLocalizedEnds A X Y l) (hkl : k ≤ l) :
    HasFixedEnds C F.rightForm F.leftForm l where
  fixedX := F.right.fixed
  fixedY := by rw [← sum_daggerTensor_mul_mul]; exact F.left.fixed
  posX := F.right.pos
  posY := F.left.pos
  left := local_of_compression h.left (fun w hw => F.right.direct w (hkl.trans hw))
  right := local_of_compression h.right (fun w hw => F.left.direct w (hkl.trans hw))
  left' := local_of_compression h.left' (fun w hw => F.right.adjoint w (hkl.trans hw))
  right' := by
    rw [daggerTensor_physicalAdjointTensor]
    refine local_of_compression ?_ (fun w hw => F.left.adjoint w (hkl.trans hw))
    rw [← daggerTensor_physicalAdjointTensor]
    exact h.right'

/-- An arbitrary localized tensor splits into irreducible channels even without
a given fusion rule. The target tensors and their multiplicities are outputs. -/
theorem HasLocalizedEnds.exists_zippers [NeZero d] (h : HasLocalizedEnds A X Y k) :
    ∃ (m : ℕ) (δ : Fin m → ℕ) (Z : ∀ i, MPOTensor d (δ i)),
      (∀ i, IsAdmissible (Z i)) ∧
      (∀ w : List (Fin d × Fin d), w ≠ [] →
        (Kraus.evalWord A w).trace = ∑ i, (Kraus.evalWord (Z i) w).trace) ∧
      HasZippers A Z Finset.univ X Y k := by
  obtain ⟨m, δ, Z, hZ, hP⟩ := exists_isAdmissible_multiBlockCompression A
  have htr := (nonempty_multiBlockCompression_iff (fun i _ => hZ i)).mp hP
  exact ⟨m, δ, Z, hZ, htr, h.stable.hasZippers _ Z (fun i _ => hZ i) htr⟩

/-- Any preassigned positive definite Perron form differs from the transported
form only by a nonzero real factor. This accommodates any normalization in (V.5)–(V.6). -/
theorem IsZipperEnd.eq_smul [NeZero d] {L : Matrix (Fin r) (Fin D) ℂ}
    {Z W : Matrix (Fin r) (Fin r) ℂ} (h : IsZipperEnd A C X Z L k)
    (hc : IsAdmissible C) (hW : W.PosDef) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∑ p, C p * W * (C p)ᴴ = (δ : ℂ) • W) :
    δ = d ∧ ∃ s : ℝ, s ≠ 0 ∧ Z = (s : ℂ) • W := by
  have : NeZero r := ⟨(dim_pos_of_exists_ne_zero hc.exists_ne_zero).ne'⟩
  have hZ : ∑ p, C p * Z * (C p)ᴴ = ((d : ℝ) : ℂ) • Z := by
    simpa using h.fixed
  have hd : 0 ≤ (d : ℝ) := by positivity
  have he : δ = d := by
    have h₁ := spectralRadius_eq_of_posDef_eigenvector_of_positive_of_nonneg (Kraus.mapLM C)
      (Kraus.isPositiveMap_mapLM C) W δ hW hδ hf
    have h₂ := spectralRadius_eq_of_posDef_eigenvector_of_positive_of_nonneg (Kraus.mapLM C)
      (Kraus.isPositiveMap_mapLM C) Z d h.pos hd hZ
    exact (ENNReal.ofReal_eq_ofReal_iff hδ hd).mp (h₁.symm.trans h₂)
  subst δ
  obtain ⟨s, hs⟩ := exists_eq_smul_of_sum_eq hc hd hW hf h.pos.isHermitian hZ
  refine ⟨rfl, s, fun h0 => ?_, hs⟩
  have ht := h.pos.trace_pos
  simp [hs, h0] at ht

end MPOTensor
