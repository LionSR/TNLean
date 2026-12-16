/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Tensor.Physical.Blocking
import TNLean.MPS.Tensor.GroundSpace.IntersectionProperty

/-!
# Boundary matrix identities

Normalized \(C,D,E\) boundary-matrix identities from Theorem 12 of
arXiv:quant-ph/0608197: from
\(A_b C_a=D_b B_a\) with right-normalized \(B\) and
\(E=\sum_a C_a B_a^\dagger\), one obtains \(D_b=A_b E\) and
\(A_b C_a=A_b E B_a\).

Also includes the block-to-letter translation of the boundary block matrix
equation (`block_matEq_of_blocked_matEq`), transporting the blocked matrix
identity for \(A^{[L_0]}\) to ordinary length-\(L_0\) and length-\(L_0 K\) word
products of \(A\); see `docs/paper-gaps/cpgsv21_normal_range_reduction.tex` for
the remaining comparison at the periodic boundary.

## References

* arXiv:quant-ph/0608197, Theorem 12, proof around \(A_b C_a=D_b A_a\) and
  \(E=\sum_a C_a A_a^\dagger\).
* [Cirac--Perez-Garcia--Schuch--Verstraete 2021] arXiv:2011.12127,
  Section IV.C, lines 2078--2079.
-/

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Two-index boundary-matrix identities in the \(C,D,E\) boundary comparison.

This abstracts the normalized matrix calculation in arXiv:quant-ph/0608197,
Theorem 12, proof lines 1446--1451.

This is the same normalized calculation when the right-normalized family is
indexed by a finite set and the left family is indexed by an arbitrary set:
\[
  A_b C_a=D_b B_a,\qquad \sum_a B_aB_a^\dagger=I.
\]
Then, with \(E=\sum_a C_aB_a^\dagger\),
\[
  D_b=A_bE,\qquad A_bC_a=A_bEB_a.
\]
-/
theorem pgvwc07_boundary_matrix_identities_of_two_index_compatibility
    {ι κ : Type*} [Fintype κ]
    (A : ι → Matrix (Fin D) (Fin D) ℂ)
    (B C : κ → Matrix (Fin D) (Fin D) ℂ)
    (Dmat : ι → Matrix (Fin D) (Fin D) ℂ)
    (hUnital : ∑ a : κ, B a * (B a)ᴴ = 1)
    (hCompat : ∀ a : κ, ∀ b : ι, A b * C a = Dmat b * B a) :
    (∀ b : ι, Dmat b = A b * (∑ a : κ, C a * (B a)ᴴ)) ∧
      (∀ a : κ, ∀ b : ι,
        A b * C a = A b * (∑ c : κ, C c * (B c)ᴴ) * B a) := by
  classical
  have hD : ∀ b : ι, Dmat b = A b * (∑ a : κ, C a * (B a)ᴴ) := by
    intro b
    calc
      Dmat b = Dmat b * 1 := by simp
      _ = Dmat b * (∑ a : κ, B a * (B a)ᴴ) := by rw [hUnital]
      _ = ∑ a : κ, Dmat b * (B a * (B a)ᴴ) := by
            rw [Matrix.mul_sum]
      _ = ∑ a : κ, (Dmat b * B a) * (B a)ᴴ := by
            exact Finset.sum_congr rfl fun a _ => by rw [Matrix.mul_assoc]
      _ = ∑ a : κ, (A b * C a) * (B a)ᴴ := by
            exact Finset.sum_congr rfl fun a _ => by rw [← hCompat a b]
      _ = ∑ a : κ, A b * (C a * (B a)ᴴ) := by
            exact Finset.sum_congr rfl fun a _ => by rw [Matrix.mul_assoc]
      _ = A b * (∑ a : κ, C a * (B a)ᴴ) := by
            rw [Matrix.mul_sum]
  refine ⟨hD, ?_⟩
  intro a b
  calc
    A b * C a = Dmat b * B a := hCompat a b
    _ = A b * (∑ c : κ, C c * (B c)ᴴ) * B a := by rw [hD b]

/-- Boundary-matrix identities in the block-diagonal intersection proof, for an
arbitrary finite index set.

Assume
\[
  A_b C_a=D_b A_a
\]
for all indices \(a,b\), and assume the right normalization
\[
  \sum_a A_aA_a^\dagger=I.
\]
Then, with \(E=\sum_a C_aA_a^\dagger\),
\[
  D_b=A_bE,\qquad A_bC_a=A_bEA_a.
\]
-/
theorem pgvwc07_boundary_matrix_identities_of_indexed_compatibility
    {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin D) (Fin D) ℂ)
    (C Dmat : ι → Matrix (Fin D) (Fin D) ℂ)
    (hUnital : ∑ a : ι, A a * (A a)ᴴ = 1)
    (hCompat : ∀ a b : ι, A b * C a = Dmat b * A a) :
    (∀ b : ι, Dmat b = A b * (∑ a : ι, C a * (A a)ᴴ)) ∧
      (∀ a b : ι,
        A b * C a = A b * (∑ c : ι, C c * (A c)ᴴ) * A a) := by
  exact pgvwc07_boundary_matrix_identities_of_two_index_compatibility
    A A C Dmat hUnital hCompat

omit [DecidableEq α] in
/-- Boundary-matrix identities in the block-diagonal intersection proof. -/
theorem pgvwc07_boundary_matrix_identities_of_compatibility
    (A : MPTensor α (Fin D))
    (C Dmat : α → Matrix (Fin D) (Fin D) ℂ)
    (hUnital : ∑ a : α, A a * (A a)ᴴ = 1)
    (hCompat : ∀ a b : α, A b * C a = Dmat b * A a) :
    (∀ b : α, Dmat b = A b * (∑ a : α, C a * (A a)ᴴ)) ∧
      (∀ a b : α,
        A b * C a = A b * (∑ c : α, C c * (A c)ᴴ) * A a) := by
  exact pgvwc07_boundary_matrix_identities_of_indexed_compatibility
    A C Dmat hUnital hCompat

omit [DecidableEq α] in
/-- Word-indexed boundary-matrix identities in the \(C,D,E\) boundary
comparison.

This is the same normalized matrix calculation with the finite index set taken
to be words of a fixed length:
\[
  A_\beta=A_{\beta_1}\cdots A_{\beta_K}.
\]
It is the algebraic form needed before the complementary-word boundary identity
in the periodic block-diagonal argument. -/
theorem pgvwc07_boundary_word_matrix_identities_of_compatibility
    (A : MPTensor α (Fin D)) {K : ℕ}
    (C Dmat : (Fin K → α) → Matrix (Fin D) (Fin D) ℂ)
    (hUnital :
      ∑ β : Fin K → α,
        Kraus.evalWord A (List.ofFn β) * (Kraus.evalWord A (List.ofFn β))ᴴ = 1)
    (hCompat : ∀ ω β : Fin K → α,
      Kraus.evalWord A (List.ofFn β) * C ω = Dmat β * Kraus.evalWord A (List.ofFn ω)) :
    (∀ β : Fin K → α,
      Dmat β =
        Kraus.evalWord A (List.ofFn β) *
          (∑ ω : Fin K → α, C ω * (Kraus.evalWord A (List.ofFn ω))ᴴ)) ∧
      (∀ ω β : Fin K → α,
        Kraus.evalWord A (List.ofFn β) * C ω =
          Kraus.evalWord A (List.ofFn β) *
            (∑ γ : Fin K → α, C γ * (Kraus.evalWord A (List.ofFn γ))ᴴ) *
              Kraus.evalWord A (List.ofFn ω)) := by
  exact pgvwc07_boundary_matrix_identities_of_indexed_compatibility
    (fun β : Fin K → α => Kraus.evalWord A (List.ofFn β)) C Dmat hUnital hCompat

omit [DecidableEq α] in
/-- Two-length word-indexed boundary-matrix identities.

This is the word-alphabet form of the \(C,D,E\) calculation in Theorem 12 of
arXiv:quant-ph/0608197, proof lines 1446--1451.

The two index sets are words of lengths \(K\) and \(M\):
\[
  A_\beta C_\rho=D_\beta B_\rho,\qquad
  \sum_\rho B_\rho B_\rho^\dagger=I.
\]
This is the word form needed when a boundary-crossing cyclic interval has a
cut word and a complementary word of different lengths. -/
theorem pgvwc07_boundary_word_matrix_identities_of_two_length_compatibility
    (A : MPTensor α (Fin D)) {K M : ℕ}
    (C : (Fin M → α) → Matrix (Fin D) (Fin D) ℂ)
    (Dmat : (Fin K → α) → Matrix (Fin D) (Fin D) ℂ)
    (hUnital :
      ∑ ρ : Fin M → α,
        Kraus.evalWord A (List.ofFn ρ) * (Kraus.evalWord A (List.ofFn ρ))ᴴ = 1)
    (hCompat : ∀ ρ : Fin M → α, ∀ β : Fin K → α,
      Kraus.evalWord A (List.ofFn β) * C ρ =
        Dmat β * Kraus.evalWord A (List.ofFn ρ)) :
    (∀ β : Fin K → α,
      Dmat β =
        Kraus.evalWord A (List.ofFn β) *
          (∑ ρ : Fin M → α, C ρ * (Kraus.evalWord A (List.ofFn ρ))ᴴ)) ∧
      (∀ ρ : Fin M → α, ∀ β : Fin K → α,
        Kraus.evalWord A (List.ofFn β) * C ρ =
          Kraus.evalWord A (List.ofFn β) *
            (∑ γ : Fin M → α, C γ * (Kraus.evalWord A (List.ofFn γ))ᴴ) *
              Kraus.evalWord A (List.ofFn ρ)) := by
  exact pgvwc07_boundary_matrix_identities_of_two_index_compatibility
    (fun β : Fin K → α => Kraus.evalWord A (List.ofFn β))
    (fun ρ : Fin M → α => Kraus.evalWord A (List.ofFn ρ))
    C Dmat hUnital hCompat

omit [DecidableEq α] in
/-- Complementary-word boundary identities, with the \(E_\rho\) formula, from a
two-length \(C,D,E\) comparison.

This is the boundary-crossing form of the calculation in Theorem 12 of
arXiv:quant-ph/0608197, proof lines 1446--1451.

Let \(X\in M_D(\mathbb C)\) be a matrix. Assume that for every complementary
word \(\rho\) and cut word \(\beta\),
\[
  A_\beta C_\rho=(X A_\beta)A_\rho,
\]
and that the complementary-word products are right-normalized. Then, for every
complementary word \(\rho\), there is a matrix \(E_\rho\) such that for every
cut word \(\beta\),
\[
  (X A_\beta)A_\rho=A_\beta E_\rho
\]
with
\[
  E_\rho=\left(\sum_\gamma C_\gamma A_\gamma^\dagger\right)A_\rho .
\]. -/
theorem pgvwc07_complementary_word_boundary_identities_formula_of_compatibility
    (A : MPTensor α (Fin D)) {K M : ℕ}
    (X : Matrix (Fin D) (Fin D) ℂ)
    (C : (Fin M → α) → Matrix (Fin D) (Fin D) ℂ)
    (hUnital :
      ∑ ρ : Fin M → α,
        Kraus.evalWord A (List.ofFn ρ) * (Kraus.evalWord A (List.ofFn ρ))ᴴ = 1)
    (hCompat : ∀ ρ : Fin M → α, ∀ β : Fin K → α,
      Kraus.evalWord A (List.ofFn β) * C ρ =
        (X * Kraus.evalWord A (List.ofFn β)) * Kraus.evalWord A (List.ofFn ρ)) :
    ∀ ρ : Fin M → α,
      ∃ E : Matrix (Fin D) (Fin D) ℂ,
        E =
          (∑ γ : Fin M → α, C γ * (Kraus.evalWord A (List.ofFn γ))ᴴ) *
            Kraus.evalWord A (List.ofFn ρ) ∧
        ∀ β : Fin K → α,
          (X * Kraus.evalWord A (List.ofFn β)) * Kraus.evalWord A (List.ofFn ρ) =
            Kraus.evalWord A (List.ofFn β) * E := by
  classical
  intro ρ
  let E₀ : Matrix (Fin D) (Fin D) ℂ :=
    ∑ γ : Fin M → α, C γ * (Kraus.evalWord A (List.ofFn γ))ᴴ
  refine ⟨E₀ * Kraus.evalWord A (List.ofFn ρ), rfl, ?_⟩
  intro β
  have hRect :
      Kraus.evalWord A (List.ofFn β) * C ρ =
        Kraus.evalWord A (List.ofFn β) * E₀ * Kraus.evalWord A (List.ofFn ρ) :=
    (pgvwc07_boundary_word_matrix_identities_of_two_length_compatibility
      (A := A) (C := C)
      (Dmat := fun β : Fin K → α => X * Kraus.evalWord A (List.ofFn β))
      hUnital hCompat).2 ρ β
  calc
    (X * Kraus.evalWord A (List.ofFn β)) * Kraus.evalWord A (List.ofFn ρ)
        = Kraus.evalWord A (List.ofFn β) * C ρ := (hCompat ρ β).symm
    _ = Kraus.evalWord A (List.ofFn β) * E₀ * Kraus.evalWord A (List.ofFn ρ) := hRect
    _ = Kraus.evalWord A (List.ofFn β) * (E₀ * Kraus.evalWord A (List.ofFn ρ)) := by
          rw [Matrix.mul_assoc]

omit [DecidableEq α] in
/-- Complementary-word boundary identities from a two-length \(C,D,E\)
comparison.

This is the boundary-crossing form of the calculation in Theorem 12 of
arXiv:quant-ph/0608197, proof lines 1446--1451.

Let \(X\in M_D(\mathbb C)\) be a matrix. Assume that for every complementary
word \(\rho\) and cut word \(\beta\),
\[
  A_\beta C_\rho=(X A_\beta)A_\rho,
\]
and that the complementary-word products are right-normalized. Then, for every
complementary word \(\rho\), there is a matrix \(E_\rho\) such that for every
cut word \(\beta\),
\[
  (X A_\beta)A_\rho=A_\beta E_\rho
\]. -/
theorem pgvwc07_complementary_word_boundary_identities_of_compatibility
    (A : MPTensor α (Fin D)) {K M : ℕ}
    (X : Matrix (Fin D) (Fin D) ℂ)
    (C : (Fin M → α) → Matrix (Fin D) (Fin D) ℂ)
    (hUnital :
      ∑ ρ : Fin M → α,
        Kraus.evalWord A (List.ofFn ρ) * (Kraus.evalWord A (List.ofFn ρ))ᴴ = 1)
    (hCompat : ∀ ρ : Fin M → α, ∀ β : Fin K → α,
      Kraus.evalWord A (List.ofFn β) * C ρ =
        (X * Kraus.evalWord A (List.ofFn β)) * Kraus.evalWord A (List.ofFn ρ)) :
    ∀ ρ : Fin M → α,
      ∃ E : Matrix (Fin D) (Fin D) ℂ,
        ∀ β : Fin K → α,
          (X * Kraus.evalWord A (List.ofFn β)) * Kraus.evalWord A (List.ofFn ρ) =
            Kraus.evalWord A (List.ofFn β) * E := by
  classical
  intro ρ
  obtain ⟨E, _hE, hIdentity⟩ :=
    pgvwc07_complementary_word_boundary_identities_formula_of_compatibility
      A X C hUnital hCompat ρ
  exact ⟨E, hIdentity⟩

omit [Fintype α] [DecidableEq α] in
/-- **Block-to-letter translation of the boundary block matrix equation.**

Suppose the blocked tensor satisfies, for every single block letter \(b\) and
every iterated block index \(c_b\) of the complement,
\[
  X \, A^{w(b)} \, A^{\mathrm{flatten}(w(c_b))} = A^{w(b)} \, Y_{c_b},
\]
where \(w(b)\) is the length-\(L_0\) word of \(b\) and \(\widetilde{w(c_b)}\) is the
length-\(L_0 K\) complement word obtained by concatenating the blocks of \(c_b\).
Then there is a complement-indexed family \(Y\)
for which the block matrix equation
\[
  X \, A^{\sigma_{\mathrm{tail}}} \, A^{\sigma_{\mathrm{comp}}}
  = A^{\sigma_{\mathrm{tail}}} \, Y_{\sigma_{\mathrm{comp}}}
\]
holds for *every* length-\(L_0\) head word \(\sigma_{\mathrm{tail}}\) and *every*
length-\(L_0 K\) complement word \(\sigma_{\mathrm{comp}}\).

The conclusion is the block matrix equation used by the boundary-matrix
commutation step. -/
theorem block_matEq_of_blocked_matEq
    {A : MPTensor α (Fin D)} {L₀ Kb : ℕ}
    {X : Matrix (Fin D) (Fin D) ℂ}
    (YB : (Fin Kb → Fin L₀ → α) → Matrix (Fin D) (Fin D) ℂ)
    (hBlk : ∀ (b : Fin L₀ → α) (cb : Fin Kb → Fin L₀ → α),
      X * Kraus.evalWord A (List.ofFn b) * Kraus.evalWord A ((List.ofFn cb).flatMap List.ofFn)
        = Kraus.evalWord A (List.ofFn b) * YB cb) :
    ∃ Y : (Fin (L₀ * Kb) → α) → Matrix (Fin D) (Fin D) ℂ,
      ∀ (s : Fin L₀ → α) (c : Fin (L₀ * Kb) → α),
        X * Kraus.evalWord A (List.ofFn s) * Kraus.evalWord A (List.ofFn c)
          = Kraus.evalWord A (List.ofFn s) * Y c := by
  refine ⟨fun c => YB (nestedBlockEquiv α (p := L₀ * Kb) (m := L₀) (e := Kb) rfl c), ?_⟩
  intro s c
  -- Regroup the complement word into `Kb` consecutive blocks of length `L₀`.
  have hcword : (List.ofFn (nestedBlockEquiv α (p := L₀ * Kb) (m := L₀) (e := Kb) rfl c)).flatMap
      List.ofFn = List.ofFn c := by
    rw [← Kraus.ofFn_blockConfigEquiv]
    simp only [nestedBlockEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact (List.ofFn_congr (Nat.mul_comm L₀ Kb) c).symm
  simpa only [hcword] using hBlk s (nestedBlockEquiv α (p := L₀ * Kb) (m := L₀) (e := Kb) rfl c)

end MPSTensor
