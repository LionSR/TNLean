/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.ProbeRank
public import TNLean.MPS.Tensor.Physical.TensorProduct
import QICLean.Kraus.NormalCommutant
import TNLean.MPS.Tensor.Physical.TensorProductSpan

/-!
# Measuring an exposed-cut ambiguity with periodic MPO data

Two local matrix units on neighbouring sites between two injective MPO layers
give the spanning probes for `MPOTensor.hasProbeRank_iff`. The only other
inputs are external matrix elements of the closed operator.
-/

@[expose] public section

noncomputable section

open MPTensor MPSTensor Matrix
open scoped Matrix Kronecker

namespace MPOTensor

variable {d D E k n : ℕ} (A : MPOTensor d D) (B : MPOTensor d E)

/-- A mark consists of the physical pairs on the two layers. For
`((i,a),(b,j))` the external output and input are `i,j`, with matrix
unit `|a⟩⟨b|` between the layers. -/
abbrev ProbeIndex (d : ℕ) := (Fin d × Fin d) × (Fin d × Fin d)

/-- Two physical marks separated by ordinary words on both arcs. Sum
over all intermediate indices at unmarked sites. -/
def separatedTable (u v : List (Fin d × Fin d)) :
    Matrix (ProbeIndex d) (ProbeIndex d) ℂ :=
  fun p q => ∑ ρ : Fin u.length → Fin d, ∑ τ : Fin v.length → Fin d,
    mpo A (u.length + 1 + (v.length + 1))
      (Fin.append (Fin.cons p.1.1 (fun i => (u.get i).1))
        (Fin.cons q.1.1 (fun i => (v.get i).1)))
      (Fin.append (Fin.cons p.1.2 ρ) (Fin.cons q.1.2 τ)) *
    mpo B (u.length + 1 + (v.length + 1))
      (Fin.append (Fin.cons p.2.1 ρ) (Fin.cons q.2.1 τ))
      (Fin.append (Fin.cons p.2.2 (fun i => (u.get i).2))
        (Fin.cons q.2.2 (fun i => (v.get i).2)))

/-- Two adjacent interventions with the unmarked sites between them
in the chosen cyclic order. -/
def interventionTable (w : List (Fin d × Fin d)) : Matrix (ProbeIndex d) (ProbeIndex d) ℂ :=
  separatedTable A B w []

/-- The virtual contraction evaluated by the physical matrix elements. -/
theorem separatedTable_apply (u v : List (Fin d × Fin d)) (p q : ProbeIndex d) :
    separatedTable A B u v p q =
      (MPSTensor.tensorProduct A B p * Kraus.evalWord (mulTensor A B) u *
        (MPSTensor.tensorProduct A B q * Kraus.evalWord (mulTensor A B) v)).trace := by
  have hw (w : List (Fin d × Fin d)) := kraus_evalWord_ofFn_pair (mulTensor A B)
    (fun i => (w.get i).1) (fun i => (w.get i).2)
  simp only [Prod.mk.eta, List.ofFn_get] at hw
  simp (disch := simp) only [separatedTable, mpo_apply, mpoMatrixEntry, List.ofFn_fin_append,
    evalWord_append, List.ofFn_cons, evalWord_cons, hw,
    evalWord_mulTensor, MPSTensor.tensorProduct, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _,
    Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _,
    Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _, Matrix.trace_submatrix_equiv,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  simp only [Finset.mul_sum, Matrix.trace_sum, ← Matrix.mul_kronecker_mul, trace_kronecker]

private theorem intervention_eq :
    interventionTable A B = probeTable (mulTensor A B) (MPSTensor.tensorProduct A B) := by
  funext w
  ext p q
  simp only [interventionTable, separatedTable_apply, Kraus.evalWord_nil, Matrix.mul_one,
    probeTable]

/-- The unrestricted two-site response determines the product bond dimension. -/
theorem rank_interventionTable_nil (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B) :
    (interventionTable A B []).rank = (D * E) * (D * E) := by
  rw [intervention_eq]
  exact rank_probeTable_nil _ _ (isInjective_tensorProduct _ _ hA hB)

/-- Two adjacent marks on rings of lengths `2` and `k+2` recover the exact
cut defect. The layers only have to be injective separately. -/
theorem hasProbeRank_interventionTable_iff (hA : Kraus.IsInjective A)
    (hB : Kraus.IsInjective B) :
    HasProbeRank (interventionTable A B) k n ↔ n ≤ (D * E) * cutDefect (mulTensor A B) k := by
  rw [intervention_eq]
  exact hasProbeRank_iff _ _ (isInjective_tensorProduct _ _ hA hB)

open ZipperPair

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {u : ι → ℕ} {v : κ → ℕ} {U : ∀ i, MPOTensor d (u i)} {V : ∀ j, MPOTensor d (v j)}
  {X Y : Matrix (Fin (D * E)) (Fin (D * E)) ℂ}
  {P : ∀ i, ZipperPair (mulTensor A B) (U i) X Y k}
  {Q : ∀ j, ZipperPair (mulTensor A B) (V j) X Y k}

/-- A purely periodic test for which changes at the exposed virtual cut are
possible. In particular, the test is independent of any access to zipper maps. -/
theorem exists_relift_iff_hasProbeRank [NeZero d] [NeZero D] [NeZero E]
    (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B)
    (hP : Complete P) (hQ : Complete Q) (M : Matrix (Σ i, Fin (u i)) (Σ j, Fin (v j)) ℂ) :
    (∃ P' Q', Relift P P' ∧ Relift Q Q' ∧ bareComparison P' Q' = comparison P Q + M) ↔
      HasProbeRank (interventionTable A B) k (D * E * M.rank) := by
  rw [exists_relift_iff_rank_le hP hQ, hasProbeRank_interventionTable_iff A B hA hB,
    Nat.mul_le_mul_left_iff (NeZero.pos (D * E))]

section Joining

variable {τ : Type*} [Fintype τ]

/-- An inner inverse exists even with redundant probes. -/
theorem exists_inner_inverse (C : Matrix τ τ ℂ) :
    ∃ G : Matrix τ τ ℂ, C * G * C = C := by
  classical
  let f := C.mulVecLin
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let g := s.comp f.range.subtype.leftInverse
  have h : f.comp (g.comp f) = f := by
    apply LinearMap.ext
    intro x
    change f (s (f.range.subtype.leftInverse (f.range.subtype (f.rangeRestrict x)))) = f x
    rw [LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))]
    exact congrArg f.range.subtype (DFunLike.congr_fun hs (f.rangeRestrict x))
  refine ⟨g.toMatrix', ?_⟩
  apply Matrix.mulVecLin_injective
  rw [Matrix.mul_assoc, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
  exact h

private def pairing (P Q : τ → Matrix (Fin D) (Fin D) ℂ) : Matrix τ τ ℂ :=
  fun i j => (P i * Q j).trace

private theorem reproduce {P : τ → Matrix (Fin D) (Fin D) ℂ} (hP : Kraus.IsInjective P)
    {G : Matrix τ τ ℂ} (hG : pairing P P * G * pairing P P = pairing P P)
    (M N : τ → Matrix (Fin D) (Fin D) ℂ) :
    pairing M P * G * pairing P N = pairing M N := by
  choose x hx using fun i => hP.exists_decomposition (M i)
  choose y hy using fun j => hP.exists_decomposition (N j)
  have left (Q : τ → Matrix (Fin D) (Fin D) ℂ) :
      pairing M Q = Matrix.of x * pairing P Q := by
    ext i j
    simp only [Matrix.mul_apply, pairing, of_apply, hx, Matrix.sum_mul, Matrix.smul_mul,
      trace_sum, trace_smul, smul_eq_mul]
  have right : pairing P N = pairing P P * (Matrix.of y)ᵀ := by
    ext i j
    simp only [Matrix.mul_apply, pairing, of_apply, transpose_apply, hy, Matrix.mul_sum,
      Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, mul_comm]
  rw [left P, left N, right, ← Matrix.mul_assoc, Matrix.mul_assoc (Matrix.of x),
    Matrix.mul_assoc (Matrix.of x), hG, Matrix.mul_assoc]

private theorem paired_intervention (w : List (Fin d × Fin d)) :
    interventionTable A B w =
      pairing (fun p => MPSTensor.tensorProduct A B p * Kraus.evalWord (mulTensor A B) w)
        (MPSTensor.tensorProduct A B) := by
  rw [intervention_eq]
  rfl

/-- Insert one more ordinary stretch. In particular the empty word and
single-letter tables determine the table at every length. -/
theorem intervention_append (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B)
    {G : Matrix (ProbeIndex d) (ProbeIndex d) ℂ}
    (hG : interventionTable A B [] * G * interventionTable A B [] = interventionTable A B [])
    (u v : List (Fin d × Fin d)) :
    interventionTable A B (u ++ v) = interventionTable A B u * G * interventionTable A B v := by
  simp only [paired_intervention, Kraus.evalWord_nil, Matrix.mul_one] at hG
  rw [paired_intervention, paired_intervention]
  have hr : interventionTable A B v = pairing (MPSTensor.tensorProduct A B)
      (fun q => Kraus.evalWord (mulTensor A B) v * MPSTensor.tensorProduct A B q) := by
    rw [paired_intervention]
    ext i j
    simp only [pairing, Matrix.mul_assoc]
  rw [hr, reproduce (isInjective_tensorProduct _ _ hA hB) hG]
  ext i j
  simp only [pairing, Kraus.evalWord_append, Matrix.mul_assoc]

/-- Move the second stretch around the ring by transposing its table.
Only ordinary transpose is needed, even for complex tensors. -/
theorem separated_eq (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B)
    {G : Matrix (ProbeIndex d) (ProbeIndex d) ℂ}
    (hG : interventionTable A B [] * G * interventionTable A B [] = interventionTable A B [])
    (u v : List (Fin d × Fin d)) :
    separatedTable A B u v = interventionTable A B u * G * (interventionTable A B v)ᵀ := by
  simp only [paired_intervention, Kraus.evalWord_nil, Matrix.mul_one] at hG
  rw [paired_intervention, paired_intervention]
  have ht (P Q : ProbeIndex d →
      Matrix (Fin (D * E)) (Fin (D * E)) ℂ) : (pairing P Q)ᵀ = pairing Q P := by
    ext i j
    exact trace_mul_comm (P j) (Q i)
  rw [ht, reproduce (isInjective_tensorProduct _ _ hA hB) hG]
  ext p q
  exact separatedTable_apply A B u v p q

/-- Two- and three-site tomography is complete for all responses with
two local marks. The other stack may have different bond dimensions. -/
theorem separatedTable_eq_iff {D' E' : ℕ} (A' : MPOTensor d D') (B' : MPOTensor d E')
    (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B)
    (hA' : Kraus.IsInjective A') (hB' : Kraus.IsInjective B') :
    separatedTable A B = separatedTable A' B' ↔
      interventionTable A B [] = interventionTable A' B' [] ∧
      ∀ p, interventionTable A B [p] = interventionTable A' B' [p] := by
  constructor
  · intro h
    exact ⟨congrFun (congrFun h []) [], fun p => congrFun (congrFun h [p]) []⟩
  · rintro ⟨h₀, h₁⟩
    obtain ⟨G, hG⟩ := exists_inner_inverse (interventionTable A B [])
    have hG' := hG
    rw [h₀] at hG'
    have he (w : List (Fin d × Fin d)) : interventionTable A B w = interventionTable A' B' w := by
      induction w with
      | nil => exact h₀
      | cons p w ih =>
        rw [show p :: w = [p] ++ w from rfl, intervention_append A B hA hB hG,
          intervention_append A' B' hA' hB' hG', h₁ p, ih]
    funext u v
    rw [separated_eq A B hA hB hG, separated_eq A' B' hA' hB' hG', he u, he v]

end Joining

end MPOTensor
