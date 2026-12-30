/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.FiniteSpectrum
public import QICLean.ManyBody.Sites.Placement.Basic
public import QICLean.ManyBody.Hamiltonian.GroundSpace
import QICLean.Analysis.Order.WeylMonotonicity

/-!
# Spectral counts and spectator sites

A supported operator has all eigenvalue multiplicities divisible by
the dimension on the omitted sites. Weyl monotonicity transfers the
result to the number of low-energy states of any smaller Hamiltonian.
These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- Tensoring with an identity repeats every characteristic root. -/
theorem Matrix.charpoly_kronecker_one {R m n : Type*} [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m m R) :
    (A ⊗ₖ (1 : Matrix n n R)).charpoly = A.charpoly ^ Fintype.card n := by
  have h : (A ⊗ₖ (1 : Matrix n n R)).charmatrix =
      A.charmatrix ⊗ₖ (1 : Matrix n n (Polynomial R)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases ha : a = b <;> by_cases hi : i = j <;>
      simp [kroneckerMap_apply, ha, hi]
  rw [Matrix.charpoly, h, det_kronecker, det_one, one_pow, mul_one]
  rfl

namespace Matrix.IsHermitian

variable {m : Type*} [Fintype m] [DecidableEq m] {H K : Matrix m m ℂ}

/-- Number of eigenvalues up to and including the given energy. -/
def countLE (hH : H.IsHermitian) (a : ℝ) : ℕ :=
  #{i | hH.eigenvalues i ≤ a}

theorem countLE_eq_sum (hH : H.IsHermitian) (a : ℝ) :
    hH.countLE a = ∑ i, if hH.eigenvalues i ≤ a then 1 else 0 := by
  rw [countLE, card_filter]

theorem countLE_antitone (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : H ≤ K) (a : ℝ) : hK.countLE a ≤ hH.countLE a :=
  card_le_card fun i hi ↦ mem_filter.mpr
    ⟨mem_univ _, (hH.eigenvalues_mono hK h i).trans (mem_filter.mp hi).2⟩

theorem countLE_mono (hH : H.IsHermitian) : Monotone hH.countLE :=
  fun _ _ h ↦ card_le_card fun _ hi ↦ mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hi).2.trans h⟩

/-- Weyl monotonicity with a scalar error. -/
theorem eigenvalues_le_add (hH : H.IsHermitian) (hK : K.IsHermitian) {w : ℝ}
    (h : H ≤ K + w • 1) (i : m) : hH.eigenvalues i ≤ hK.eigenvalues i + w := by
  unfold Matrix.IsHermitian.eigenvalues
  rw [← hK.eigenvalues₀_add_algebraMap]
  apply hH.eigenvalues₀_mono
  rwa [Algebra.algebraMap_eq_smul_one]

theorem countLE_add (hH : H.IsHermitian) (hK : K.IsHermitian) {w : ℝ}
    (h : H ≤ K + w • 1) (a : ℝ) : hK.countLE a ≤ hH.countLE (a + w) :=
  card_le_card fun i hi ↦ mem_filter.mpr ⟨mem_univ _,
    (hH.eigenvalues_le_add hK h i).trans (add_le_add_left (mem_filter.mp hi).2 w)⟩

end Matrix.IsHermitian

namespace ManyBody

section Count

variable {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℂ} {E Δ a : ℝ}

theorem finrank_groundSpace_eq_card (hH : H.IsHermitian) (E : ℝ) :
    Module.finrank ℂ (groundSpace H E) = #{i | hH.eigenvalues i = E} := by
  unfold groundSpace
  rw [hH.finrank_eigenspace_of_charpoly (d := fun i ↦ (hH.eigenvalues i : ℂ))
    hH.charpoly_eq, Fintype.card_subtype]
  simp

theorem groundSpace_ne_bot_iff_exists_eigenvalue (hH : H.IsHermitian) (E : ℝ) :
    groundSpace H E ≠ ⊥ ↔ ∃ i, hH.eigenvalues i = E := by
  rw [ne_eq, ← Submodule.finrank_eq_zero, finrank_groundSpace_eq_card hH, ← ne_eq,
    ← Nat.pos_iff_ne_zero,
    Finset.card_pos]
  simp [Finset.Nonempty]

theorem finrank_groundSpace_le_countLE (hH : H.IsHermitian) (ha : E ≤ a) :
    Module.finrank ℂ (groundSpace H E) ≤ hH.countLE a := by
  rw [finrank_groundSpace_eq_card hH]
  exact card_le_card fun i hi ↦ mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hi).2.trans_le ha⟩

/-- Every cutoff strictly inside a spectral gap counts only ground states. -/
theorem IsGapped.countLE_eq (hg : IsGapped H E Δ) (hH : H.IsHermitian)
    (ha : E ≤ a) (ha' : a < E + Δ) :
    hH.countLE a = Module.finrank ℂ (groundSpace H E) := by
  rw [finrank_groundSpace_eq_card hH, IsHermitian.countLE]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  rcases ((isGapped_iff_eigenvalues hH).mp hg).2 i with he | he
  · simp [he, ha]
  · exact iff_of_false (by linarith) (by linarith)

/-- At any cutoff below the excited spectrum the count cannot exceed
the dimension of the ground space. -/
theorem IsGapped.countLE_le (hg : IsGapped H E Δ) (hH : H.IsHermitian)
    (ha : a < E + Δ) :
    hH.countLE a ≤ Module.finrank ℂ (groundSpace H E) := by
  rw [finrank_groundSpace_eq_card hH]
  exact card_le_card fun i hi ↦ mem_filter.mpr ⟨mem_univ _,
    (((isGapped_iff_eigenvalues hH).mp hg).2 i).resolve_right
      (not_le.mpr ((mem_filter.mp hi).2.trans_lt ha))⟩

end Count

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {D : Finset V} {K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ}
  {H A : Matrix (Config X) (Config X) ℂ} {E a : ℝ}

/-- The characteristic polynomial of a placed local operator. -/
theorem charpoly_place (D : Finset V) (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) :
    (place D K).charpoly = K.charpoly ^ Fintype.card (ComplConfig X D) := by
  rw [place, charpoly_reindex, charpoly_kronecker_one]

/-- The exterior alphabet indexes identical copies of the local spectrum. -/
theorem exists_equiv_eigenvalues_place (hK : K.IsHermitian) :
    ∃ e : ComplConfig X D × RegionConfig X D ≃ Config X,
      ∀ p, (isHermitian_place hK).eigenvalues (e p) = hK.eigenvalues p.2 := by
  have h : (place D K).charpoly =
      ∏ p : ComplConfig X D × RegionConfig X D,
        (Polynomial.X - Polynomial.C (hK.eigenvalues p.2 : ℂ)) := by
    simp only [charpoly_place, Fintype.prod_prod_type, prod_const, card_univ]
    rw [hK.charpoly_eq]
    rfl
  obtain ⟨e, he⟩ := (isHermitian_place hK).exists_equiv_eigenvalues_of_charpoly h
  exact ⟨e, fun p ↦ Complex.ofReal_inj.mp (he p)⟩

/-- Exact multiplicity after placing a term on a larger system. -/
theorem finrank_groundSpace_place (hK : K.IsHermitian) (E : ℝ) :
    Module.finrank ℂ (groundSpace (place D K) E) =
      Fintype.card (ComplConfig X D) * Module.finrank ℂ (groundSpace K E) := by
  obtain ⟨e, he⟩ := exists_equiv_eigenvalues_place hK
  rw [finrank_groundSpace_eq_card (isHermitian_place hK), finrank_groundSpace_eq_card hK,
    card_filter, card_filter, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [he, sum_const, card_univ, smul_eq_mul]

/-- Exact cumulative spectral count of a placed term. -/
theorem countLE_place (hK : K.IsHermitian) (a : ℝ) :
    (isHermitian_place hK).countLE a = Fintype.card (ComplConfig X D) * hK.countLE a := by
  obtain ⟨e, he⟩ := exists_equiv_eigenvalues_place hK
  rw [IsHermitian.countLE_eq_sum, IsHermitian.countLE_eq_sum, ← e.sum_comp,
    Fintype.sum_prod_type]
  simp only [he, sum_const, card_univ, smul_eq_mul]

variable [∀ v, Nonempty (X v)]

/-- Any nonempty energy window below a cutoff for a supported operator
contains a multiple of the spectator dimension. -/
theorem card_complConfig_dvd_countLE (hH : H.IsHermitian)
    (hD : H ∈ supportedOperators X D) (a : ℝ) :
    Fintype.card (ComplConfig X D) ∣ hH.countLE a := by
  obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hD
  have hK : K.IsHermitian := place_injective (X := X) D (by rw [place_conjTranspose, hH.eq])
  exact ⟨_, countLE_place hK a⟩

/-- If `A` is supported on `D` and dominates `H`, a single eigenvalue
of `A` up to a cutoff forces a full spectator dimension of low-energy
states of `H`. -/
theorem card_complConfig_le_countLE (hH : H.IsHermitian) (hA : A.IsHermitian)
    (hD : A ∈ supportedOperators X D) (hle : H ≤ A) (ha : 0 < hA.countLE a) :
    Fintype.card (ComplConfig X D) ≤ hH.countLE a :=
  (Nat.le_of_dvd ha (card_complConfig_dvd_countLE hA hD a)).trans
    (hH.countLE_antitone hA hle a)

/-- A supported majorant cannot have an eigenvalue below the first
excitation when the spectator dimension exceeds the ground degeneracy. -/
theorem IsGapped.le_energy_of_le_supported (hg : IsGapped H E a)
    (hH : H.IsHermitian) (hA : A.IsHermitian) (hD : A ∈ supportedOperators X D)
    (hle : H ≤ A) (hd : Module.finrank ℂ (groundSpace H E) < Fintype.card (ComplConfig X D))
    {F : ℝ} (hF : groundSpace A F ≠ ⊥) : E + a ≤ F := by
  by_contra! h
  have hpos := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hF)
  have h₁ := card_complConfig_le_countLE hH hA hD hle
    (hpos.trans_le (finrank_groundSpace_le_countLE hA le_rfl))
  exact hd.not_ge (h₁.trans (hg.countLE_le hH h))

end ManyBody
