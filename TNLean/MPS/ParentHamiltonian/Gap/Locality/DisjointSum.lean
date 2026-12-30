/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.LevelCount
public import QICLean.ManyBody.Hamiltonian.SupportedGroundCutoff
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.ManyBody.Sites.Twirl

/-!
# Addition of spectra on disjoint regions

For disjoint supported Hermitian terms every sum of two energies
occurs, including all pairs of excited energies. This extends the
regional ground-energy addition used in area-law arguments.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix.IsHermitian

variable {m : Type*} [Fintype m] [DecidableEq m] {A B U : Matrix m m ℂ}

private theorem spectrum_of_diagonalization (hA : A.IsHermitian)
    (hU : Uᴴ * U = 1) {d : m → ℝ} (h : A = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) :
    spectrum ℝ A = Set.range d := by
  have he : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i : ℂ)) := by
    rw [h, charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, charpoly_diagonal]
  obtain ⟨e, he'⟩ := hA.exists_equiv_eigenvalues_of_charpoly he
  have hd : d = hA.eigenvalues ∘ e := funext fun i ↦ (Complex.ofReal_inj.mp (he' i)).symm
  rw [hd, hA.spectrum_real_eq_range_eigenvalues, e.surjective.range_comp]

/-- Commutation puts the spectrum of the sum inside the set of
all pairwise sums. -/
theorem exists_add_of_mem_spectrum (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hc : Commute A B) {x : ℝ} (hx : x ∈ spectrum ℝ (A + B)) :
    ∃ a ∈ spectrum ℝ A, ∃ b ∈ spectrum ℝ B, x = a + b := by
  obtain ⟨U, a, b, hU, -, ha, hb⟩ := exists_unitary_diagonal_of_commute hA hB hc.eq
  have hab : A + B = U * diagonal (fun i ↦ ((a i + b i : ℝ) : ℂ)) * Uᴴ := by
    simp only [Complex.ofReal_add, ← diagonal_add, Matrix.mul_add, Matrix.add_mul, ← ha, ← hb]
  rw [spectrum_of_diagonalization (hA.add hB) hU (d := fun i ↦ a i + b i) hab] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [spectrum_of_diagonalization hA hU ha, spectrum_of_diagonalization hB hU hb]
  exact ⟨a i, ⟨i, rfl⟩, b i, ⟨i, rfl⟩, rfl⟩

end Matrix.IsHermitian

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {D S : Finset V}
  {A B : Matrix (Config X) (Config X) ℂ} {a b : ℝ}

/-- Every level admits a supported spectral filter with nonzero trace. -/
theorem exists_supported_level (hA : A.IsHermitian) (hm : A ∈ supportedOperators X D)
    (ha : a ∈ spectrum ℝ A) :
    ∃ P ∈ supportedOperators X D, P.trace ≠ 0 ∧ A * P = (a : ℂ) • P := by
  let f : ℝ → ℝ := fun x ↦ if x = a then 1 else 0
  have hf (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ A) :=
    A.finite_real_spectrum.continuousOn g
  refine ⟨cfc f A, cfc_mem_supportedOperators f hm, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ ha
    have ht : (cfc f A).trace = (#{j | hA.eigenvalues j = a} : ℂ) := by
      simp [hA.cfc_eq, hA.trace_cfc_eq_sum, f]
    rw [ht]
    exact Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  · have he : (fun x : ℝ ↦ x * f x) = fun x ↦ a * f x := by
      ext x
      by_cases hx : x = a <;> simp [f, hx]
    have ht := congrArg (fun g ↦ cfc g A) he
    rw [cfc_mul (fun x : ℝ ↦ x) f A (hf _) (hf _), cfc_id' ℝ A hA.isSelfAdjoint,
      cfc_const_mul a f A (hf _)] at ht
    rwa [Complex.coe_smul]

/-- Disjointness realizes every pair of energies as a sum. -/
theorem add_mem_spectrum_of_disjoint (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hm : A ∈ supportedOperators X D) (hn : B ∈ supportedOperators X S)
    (hDS : Disjoint D S) (ha : a ∈ spectrum ℝ A) (hb : b ∈ spectrum ℝ B) :
    a + b ∈ spectrum ℝ (A + B) := by
  obtain ⟨P, hP, hp, haP⟩ := exists_supported_level hA hm ha
  obtain ⟨Q, hQ, hq, hbQ⟩ := exists_supported_level hB hn hb
  have htr := trace_mul_ne_zero_of_disjoint hDS hP hQ hp hq
  have hnon : P * Q ≠ 0 := fun he ↦ htr (by rw [he, trace_zero])
  have hc := commute_of_mem_supportedOperators_of_disjoint hn hP hDS.symm
  have he : (A + B) * (P * Q) = ((a + b : ℝ) : ℂ) • (P * Q) := by
    rw [Matrix.add_mul, ← Matrix.mul_assoc, haP, ← Matrix.mul_assoc, hc.eq,
      Matrix.mul_assoc P B, hbQ, Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_add, add_smul]
  rw [(hA.add hB).spectrum_real_eq_range_eigenvalues]
  apply (groundSpace_ne_bot_iff_exists_eigenvalue (hA.add hB) _).mp
  obtain ⟨i, j, hne⟩ : ∃ i j, (P * Q) i j ≠ 0 := by
    by_contra! h
    exact hnon (Matrix.ext fun i j ↦ h i j)
  refine (Submodule.ne_bot_iff _).mpr ⟨WithLp.toLp 2 (fun i ↦ (P * Q) i j), ?_, ?_⟩
  · rw [mem_groundSpace_iff_mulVec]
    exact funext fun i ↦ congrArg (fun M ↦ M i j) he
  · intro hz
    exact hne (congrArg (fun v : EuclideanSpace ℂ (Config X) ↦ v i) hz)

end ManyBody
