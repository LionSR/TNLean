/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Fibonacci.PairStackLetters
import TNLean.MPS.FundamentalTheorem.Compression.SparseEvaluation

/-!
# Exact certificates for the Fibonacci input ranks

These are ordinary matrix identities over `GoldenInt`, where σ⁴ + σ² = 1.
The first inverse propagates the three-layer certificate to any higher stack.
The other inverses use only columns outside the path space.

## References

* Bultinck et al., arXiv:1511.08090, (148), for the scalar entries of the F-symbols.
* The minors and inverses are calculated here for the pair tensor.
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker
open MPOTensor GoldenInt

namespace FibonacciCompression.PairStack

private def vertexInv : Matrix (Fin 3) (Fin 3) GoldenInt :=
  !![-sigma ^ 3, sigma ^ 2, sigma ^ 4;
     1, -sigma ^ 3, sigma ^ 3;
     sigma ^ 3, sigma ^ 4, -sigma ^ 4]

private theorem vertex_inv : vertex * vertexInv = 1 := by
  decide_sparse

private def row₂ : Fin 3 → Bond 1 := ![1, 2, 7]
private def col₂ : Fin 3 → Bond 1 := ![0, 5, 6]

private def inv₂ : Matrix (Fin 3) (Fin 3) GoldenInt :=
  !![-sigma ^ 3, ⟨0, 1, 0, 1⟩, 1;
     1, -1, 0;
     sigma ^ 3, sigma, 0]

private theorem minor₂ : (power 1).submatrix row₂ col₂ * inv₂ = 1 := by
  decide_sparse

private def row₃ : Fin 8 → Bond 2 := ![3, 7, 8, 10, 11, 21, 25, 26]
private def col₃ : Fin 8 → Bond 2 := ![0, 1, 2, 4, 5, 9, 13, 16]

private def inv₃ : Matrix (Fin 8) (Fin 8) GoldenInt :=
  !![sigma ^ 2, -sigma, -sigma ^ 3, -sigma, -sigma ^ 3, -sigma ^ 3, sigma ^ 2, sigma ^ 4;
     ⟨0, -1, 0, -1⟩, sigma ^ 2, -sigma ^ 2, sigma ^ 2, -sigma ^ 2, 1, -sigma ^ 3, sigma ^ 3;
     -sigma ^ 2, -sigma ^ 3, sigma ^ 3, -sigma ^ 3, sigma ^ 3, sigma ^ 3, sigma ^ 4, -sigma ^ 4;
     0, 0, 0, ⟨0, 1, 0, 1⟩, ⟨0, 2, 0, 1⟩, 0, 0, 0;
     0, 0, 0, ⟨1, 0, 1, 0⟩, 0, 0, 0, 0;
     0, ⟨1, 0, 1, 0⟩, 0, 0, 0, 0, 0, 0;
     ⟨0, 2, 0, 1⟩, ⟨-2, 0, -1, 0⟩, ⟨2, 0, 1, 0⟩, 0, 0, 0, 0, 0;
     ⟨2, 0, 1, 0⟩, 0, 0, 0, 0, 0, 0, 0]

private theorem minor₃ : (power 2).submatrix row₃ col₃ * inv₃ = 1 := by
  decide_sparse

private def null₂ : Matrix (Bond 1) (Fin 1) GoldenInt :=
  Matrix.of fun i _ ↦ ![-sigma ^ 2, 0, 0, 0, 1, sigma ^ 3, -sigma ^ 4, 0, 0] i

private theorem null₂_eq : ∀ p : Bond 1, compatible 1 p = true →
    null₂ p 0 = 0 ∧ (power 1 * null₂) p 0 = 0 := by
  decide_sparse

/-- Linear combinations of off-path columns of the τ register can set the
chosen path entries arbitrarily. -/
def OffPathDual {n : ℕ} {κ : Type} [DecidableEq κ] (r : κ → Path n) : Prop :=
  ∃ K : Matrix (Bond n) κ ℂ, (∀ p : Path n, ∀ i, K p.val i = 0) ∧
    (weight n).submatrix (fun i ↦ (r i).val) id * K = 1

private theorem dual_of_minor {n k : ℕ} (r c : Fin k → Bond n)
    (hr : ∀ i, compatible n (r i) = true) (hc : ∀ i, compatible n (c i) = false)
    {V : Matrix (Fin k) (Fin k) GoldenInt} (h : (power n).submatrix r c * V = 1) :
    OffPathDual (n := n) (fun i ↦ ⟨r i, hr i⟩) := by
  let E := (1 : Matrix (Bond n) (Bond n) ℂ).submatrix (Equiv.refl _) c
  refine ⟨E * MPSTensor.complexOfGolden V, ?_, ?_⟩
  · intro p i
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hne : p.val ≠ c j := fun e ↦ by simpa [← e, p.property] using hc j
    simp [E, hne]
  · rw [← Matrix.mul_assoc, Matrix.mul_submatrix_one]
    exact Matrix.complexOfRing_mul_eq_one goldenToComplex h

/-- Three independent rows in the two-copy off-path block. -/
theorem dual_two : ∃ r : Fin 3 → Path 1, OffPathDual r :=
  ⟨_, dual_of_minor row₂ col₂ (by decide) (by decide) minor₂⟩

private theorem dual_three : OffPathDual (id : Path 2 → Path 2) := by
  let r : Fin 8 → Path 2 := fun i ↦ ⟨row₃ i, (by decide : ∀ i, compatible 2 (row₃ i) = true) i⟩
  have hr : Function.Bijective r := by
    rw [Fintype.bijective_iff_injective_and_card, card_path]
    exact ⟨fun i j h ↦ (by decide : ∀ i j, row₃ i = row₃ j → i = j) i j
      (congrArg Subtype.val h), by decide⟩
  let e := Equiv.ofBijective r hr
  have hd : OffPathDual r := dual_of_minor row₃ col₃ (by decide) (by decide) minor₃
  obtain ⟨K, hk, hw⟩ := hd
  refine ⟨K.submatrix (Equiv.refl _) e.symm, fun p i ↦ hk p _, ?_⟩
  have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℂ ↦ M.submatrix e.symm e.symm) hw
  rw [Matrix.submatrix_mul _ _ _ (Equiv.refl _) _ (Equiv.refl _).bijective] at h
  change (weight 2).submatrix (fun i ↦ (e (e.symm i)).val) id *
    K.submatrix (Equiv.refl _) e.symm = Matrix.submatrix 1 e.symm e.symm at h
  simpa [Matrix.submatrix_one_equiv] using h

private def peel (n : ℕ) (p : Path (n + 1)) : Path n × Fin 3 :=
  (⟨(split n p.val).1, (Bool.and_eq_true _ _ |>.mp p.property).1⟩, (split n p.val).2)

private theorem peel_injective (n : ℕ) : Function.Injective (peel n) := by
  intro p q h
  apply Subtype.ext
  apply (split n).injective
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (congrArg Subtype.val h₁) h₂

private theorem dual_succ {n : ℕ} (h : OffPathDual (id : Path n → Path n)) :
    OffPathDual (id : Path (n + 1) → Path (n + 1)) := by
  obtain ⟨K, hk, hw⟩ := h
  let V := MPSTensor.complexOfGolden vertexInv
  have hv : weight 0 * V = 1 := Matrix.complexOfRing_mul_eq_one goldenToComplex vertex_inv
  refine ⟨(K ⊗ₖ V).submatrix (split n) (peel n), ?_, ?_⟩
  · intro p i
    change K (peel n p).1.val (peel n i).1 * V _ _ = _
    rw [hk, zero_mul]
  · have hW : (weight (n + 1)).submatrix (fun p : Path (n + 1) ↦ p.val) id =
        ((weight n).submatrix (fun p : Path n ↦ p.val) id ⊗ₖ weight 0).submatrix
          (peel n) (split n) := by
      ext p q
      exact weight_succ n p.val q
    dsimp only [id_eq] at hw ⊢
    rw [hW, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hw, hv,
      Matrix.one_kronecker_one]
    ext p q
    simp [Matrix.one_apply, (peel_injective n).eq_iff]

/-- Every path row has an independent off-path test from three copies onward. -/
theorem dual_all (n : ℕ) : OffPathDual (id : Path (n + 2) → Path (n + 2)) := by
  induction n with
  | zero => exact dual_three
  | succ _ ih => exact dual_succ ih

/-- At two layers one direction is invisible to both registers. -/
theorem invisible_two : ∃ x : Bond 1 → ℂ, x ≠ 0 ∧
    ∀ p : Path 1, x p.val = 0 ∧ (weight 1 *ᵥ x) p.val = 0 := by
  let Z := MPSTensor.complexOfGolden null₂
  refine ⟨fun i ↦ Z i 0, ?_, ?_⟩
  · intro h
    have he : goldenToComplex 1 = 0 := congrFun h 4
    simp at he
  · intro p
    obtain ⟨ha, hb⟩ := null₂_eq p.val p.property
    constructor
    · change goldenToComplex (null₂ p.val 0) = _
      rw [ha, map_zero]
    · change (Matrix.complexOfRing goldenToComplex (power 1) *
        Matrix.complexOfRing goldenToComplex null₂) p.val 0 = _
      rw [← Matrix.complexOfRing_mul, Matrix.complexOfRing_apply, hb, map_zero]

end FibonacciCompression.PairStack
