/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.NumberSector
public import TNLean.Algebra.MinimumInterval

/-!
# Arbitrary potentials depending on particle number

For a number-preserving spin Hamiltonian we may shift each sector
independently. The new ground energy is the lower envelope of the
shifted sector minima. A gap requires separation from all higher
sectors and a gap within every minimizing sector. Their multiplicities
add, including at a crossing. No quadratic structure is assumed.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped ComplexOrder

namespace ManyBody.Fermion

variable {V : Type*} [Fintype V] {H : Matrix (V → Fin 2) (V → Fin 2) ℂ}

/-- Add the potential `f(k)` on each spin sector of weight `k`. -/
def addNumberPotential (H : Matrix (V → Fin 2) (V → Fin 2) ℂ) (f : ℕ → ℝ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  H + diagonal fun σ ↦ (f (occupied σ).card : ℂ)

theorem isHermitian_addNumberPotential (hH : H.IsHermitian) (f : ℕ → ℝ) :
    (addNumberPotential H f).IsHermitian :=
  hH.add (isHermitian_diagonal_of_self_adjoint _ (by ext; simp))

theorem numberSector_addNumberPotential (H : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (f : ℕ → ℝ) (k : ℕ) :
    numberSector (addNumberPotential H f) k = numberSector H k + (f k : ℂ) • 1 := by
  unfold numberSector addNumberPotential
  rw [submatrix_add, Pi.add_apply, Pi.add_apply, submatrix_diagonal _ _ Subtype.val_injective,
    smul_one_eq_diagonal]
  congr 2
  funext σ
  simp [σ.property]

theorem image_card_occupied (V : Type*) [Fintype V] [DecidableEq V] :
    univ.image (fun σ : V → Fin 2 ↦ (occupied σ).card) = range (Fintype.card V + 1) := by
  ext k
  simp only [mem_image, mem_univ, true_and, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    exact card_le_univ _
  intro hk
  obtain ⟨s, hs⟩ := powersetCard_nonempty.mpr (show k ≤ (univ : Finset V).card by simpa)
  refine ⟨occupiedEquiv.symm s, ?_⟩
  change (occupiedEquiv (occupiedEquiv.symm s)).card = k
  rw [Equiv.apply_symm_apply, (mem_powersetCard.mp hs).2]

variable [DecidableEq V]

private theorem shifted_level (f : ℕ → ℝ) (k : ℕ) (E : ℝ) :
    groundSpace (numberSector (addNumberPotential H f) k) E =
      groundSpace (numberSector H k) (E - f k) := by
  simpa only [numberSector_addNumberPotential, Complex.ofReal_neg, neg_smul, sub_neg_eq_add,
    sub_add_cancel] using groundSpace_sub_smul_one (numberSector H k) (-f k) (E - f k)

/-- The shifted spectrum is the union of the sector spectra. -/
theorem hasEigenvalue_addNumberPotential_iff (hH : H.IsHermitian)
    (hb : H.BlockTriangular (fun σ ↦ (occupied σ).card)) (f : ℕ → ℝ) {μ : ℂ} :
    Module.End.HasEigenvalue (toEuclideanLin (addNumberPotential H f)) μ ↔
      ∃ k ≤ Fintype.card V, ∃ r : ℝ,
        Module.End.HasEigenvalue (toEuclideanLin (numberSector H k)) (r : ℂ) ∧
        μ = ↑(r + f k) := by
  have ht : (addNumberPotential H f).BlockTriangular (fun σ ↦ (occupied σ).card) :=
    hb.add (blockTriangular_diagonal _)
  rw [ht.hasEigenvalue_iff, image_card_occupied]
  simp only [mem_range, Nat.lt_succ_iff]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  change Module.End.HasEigenvalue (toEuclideanLin (numberSector (addNumberPotential H f) k)) μ ↔ _
  constructor
  · intro h
    have hh : (numberSector (addNumberPotential H f) k).IsHermitian :=
      (isHermitian_addNumberPotential hH f).submatrix _
    obtain ⟨i, rfl⟩ := hh.hasEigenvalue_toEuclideanLin_iff.mp h
    refine ⟨hh.eigenvalues i - f k, ?_, by rw [sub_add_cancel]⟩
    rw [Module.End.hasEigenvalue_iff]
    change groundSpace _ _ ≠ ⊥
    rw [← shifted_level]
    exact Module.End.hasEigenvalue_iff.mp h
  rintro ⟨r, hr, rfl⟩
  rw [Module.End.hasEigenvalue_iff]
  change groundSpace _ _ ≠ ⊥
  rw [shifted_level, add_sub_cancel_right]
  exact Module.End.hasEigenvalue_iff.mp hr

/-- Every eigenspace multiplicity is a sum of multiplicities at the
corresponding unshifted sector energies. -/
theorem finrank_groundSpace_addNumberPotential (hH : H.IsHermitian)
    (hb : H.BlockTriangular (fun σ ↦ (occupied σ).card)) (f : ℕ → ℝ) (E : ℝ) :
    Module.finrank ℂ (groundSpace (addNumberPotential H f) E) =
      ∑ k ∈ range (Fintype.card V + 1),
        Module.finrank ℂ (groundSpace (numberSector H k) (E - f k)) := by
  have ht : (addNumberPotential H f).BlockTriangular (fun σ ↦ (occupied σ).card) :=
    hb.add (blockTriangular_diagonal _)
  rw [groundSpace, (isHermitian_addNumberPotential hH f).finrank_eigenspace_of_blockTriangular ht,
    image_card_occupied]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← shifted_level]
  rfl

variable {e : ℕ → ℝ} {k : ℕ} {δ : ℝ}

/-- **Exact gap at a proposed minimizing sector.** Higher sectors
are tested only at their lowest level. Every sector tied with `k`
must separately have the desired gap. -/
theorem isGapped_addNumberPotential_iff (hH : H.IsHermitian)
    (hb : H.BlockTriangular (fun σ ↦ (occupied σ).card))
    (he : ∀ j ≤ Fintype.card V, IsLeast {r : ℝ | Module.End.HasEigenvalue
      (toEuclideanLin (numberSector H j)) (r : ℂ)} (e j))
    (hk : k ≤ Fintype.card V) (f : ℕ → ℝ) :
    IsGapped (addNumberPotential H f) (e k + f k) δ ↔
      ∀ j ≤ Fintype.card V, if e j + f j = e k + f k then
        IsGapped (numberSector H j) (e j) δ else e k + f k + δ ≤ e j + f j := by
  have h (μ) := hasEigenvalue_addNumberPotential_iff hH hb f (μ := μ)
  constructor
  · intro hg j hj
    split
    · rename_i heq
      refine ⟨Module.End.hasEigenvalue_iff.mp (he j hj).1, fun μ hμ ↦ ?_⟩
      have hh : (numberSector H j).IsHermitian := hH.submatrix _
      obtain ⟨i, rfl⟩ := hh.hasEigenvalue_toEuclideanLin_iff.mp hμ
      have hv := hg.2 _ ((h _).mpr ⟨j, hj, _, hμ, rfl⟩)
      rw [Complex.ofReal_inj, Complex.real_le_real] at hv ⊢
      exact hv.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith)
    · rename_i hne
      have hv := hg.2 _ ((h _).mpr ⟨j, hj, _, (he j hj).1, rfl⟩)
      rw [Complex.ofReal_inj, Complex.real_le_real] at hv
      exact hv.resolve_left hne
  intro hg
  refine ⟨Module.End.hasEigenvalue_iff.mp ((h _).mpr ⟨k, hk, _, (he k hk).1, rfl⟩), fun μ hμ ↦ ?_⟩
  obtain ⟨j, hj, r, hr, rfl⟩ := (h μ).mp hμ
  rw [Complex.ofReal_inj, Complex.real_le_real]
  specialize hg j hj
  split at hg
  · have hv := hg.2 _ hr
    rw [Complex.ofReal_inj, Complex.real_le_real] at hv
    exact hv.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith)
  exact Or.inr (hg.trans (add_le_add_left ((he j hj).2 hr) _))

/-- If `k` minimizes the shifted energy, the ground degeneracy is
the sum of the ground degeneracies of precisely the tied sectors. -/
theorem finrank_groundSpace_addNumberPotential_of_min (hH : H.IsHermitian)
    (hb : H.BlockTriangular (fun σ ↦ (occupied σ).card))
    (he : ∀ j ≤ Fintype.card V, IsLeast {r : ℝ | Module.End.HasEigenvalue
      (toEuclideanLin (numberSector H j)) (r : ℂ)} (e j))
    (f : ℕ → ℝ) (hmin : ∀ j ≤ Fintype.card V, e k + f k ≤ e j + f j) :
    Module.finrank ℂ (groundSpace (addNumberPotential H f) (e k + f k)) =
      ∑ j ∈ range (Fintype.card V + 1), if e j + f j = e k + f k then
        Module.finrank ℂ (groundSpace (numberSector H j) (e j)) else 0 := by
  rw [finrank_groundSpace_addNumberPotential hH hb]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  split
  · rename_i heq
    rw [← heq, add_sub_cancel_right]
  rename_i hne
  have hz : groundSpace (numberSector H j) (e k + f k - f j) = ⊥ := by
    by_contra hn
    have hl := (he j hj').2 (Module.End.hasEigenvalue_iff.mpr hn)
    exact hne (le_antisymm (by linarith) (hmin j hj'))
  rw [hz, finrank_bot]


variable {l u : ℕ} {f : ℕ → ℝ}

/-- With a minimum interval, just two inter-sector comparisons are
enough, regardless of the dimension of the space. -/
theorem isGapped_addNumberPotential_iff_of_interval (hH : H.IsHermitian)
    (hb : H.BlockTriangular (fun σ ↦ (occupied σ).card))
    (he : ∀ j ≤ Fintype.card V, IsLeast {r : ℝ | Module.End.HasEigenvalue
      (toEuclideanLin (numberSector H j)) (r : ℂ)} (e j))
    (hm : IsMinimumInterval (fun j ↦ e j + f j) (Fintype.card V) l u) :
    IsGapped (addNumberPotential H f) (e l + f l) δ ↔
      (0 < l → δ ≤ e (l - 1) + f (l - 1) - (e l + f l)) ∧
      (u < Fintype.card V → δ ≤ e (u + 1) + f (u + 1) - (e u + f u)) ∧
      ∀ j, l ≤ j → j ≤ u → IsGapped (numberSector H j) (e j) δ := by
  rw [isGapped_addNumberPotential_iff hH hb he (hm.le.trans hm.upper)]
  have hu : e u + f u = e l + f l := hm.eq hm.le le_rfl
  constructor
  · intro h
    refine ⟨fun hl ↦ ?_, fun hN ↦ ?_, fun j h₁ h₂ ↦ ?_⟩
    · specialize h (l - 1) ((Nat.sub_le _ _).trans (hm.le.trans hm.upper))
      rw [ite_eq_right (hm.lt_left hl).ne'] at h
      exact le_sub_iff_add_le'.mpr h
    · specialize h (u + 1) hN
      rw [ite_eq_right (hm.lt_right hN).ne'] at h
      rw [hu]
      exact le_sub_iff_add_le'.mpr h
    · specialize h j (h₂.trans hm.upper)
      rwa [ite_eq_left (hm.eq h₁ h₂)] at h
  rintro ⟨hl, hr, hg⟩ j hj
  simp only [hm.eq_iff hj]
  split
  · rename_i h
    exact hg j h.1 h.2
  rename_i h
  rcases lt_or_ge j l with h₁ | h₁
  · exact (le_sub_iff_add_le'.mp (hl (by omega))).trans (hm.left_le h₁)
  have h₂ : u < j := by omega
  rw [← hu]
  exact (le_sub_iff_add_le'.mp (hr (h₂.trans_le hj))).trans (hm.right_le h₂ hj)

/-- On a minimum interval the total ground degeneracy is the sum of
the individual sector degeneracies on that interval. -/
theorem finrank_groundSpace_addNumberPotential_of_interval (hH : H.IsHermitian)
    (hb : H.BlockTriangular (fun σ ↦ (occupied σ).card))
    (he : ∀ j ≤ Fintype.card V, IsLeast {r : ℝ | Module.End.HasEigenvalue
      (toEuclideanLin (numberSector H j)) (r : ℂ)} (e j))
    (hm : IsMinimumInterval (fun j ↦ e j + f j) (Fintype.card V) l u) :
    Module.finrank ℂ (groundSpace (addNumberPotential H f) (e l + f l)) =
      ∑ j ∈ Icc l u, Module.finrank ℂ (groundSpace (numberSector H j) (e j)) := by
  rw [finrank_groundSpace_addNumberPotential_of_min hH hb he f (fun _ ↦ hm.min_le), ← sum_filter]
  have hs : (range (Fintype.card V + 1)).filter (fun j ↦ e j + f j = e l + f l) = Icc l u := by
    ext j
    rw [mem_filter, mem_range, Nat.lt_succ_iff, mem_Icc]
    exact ⟨fun h ↦ (hm.eq_iff h.1).mp h.2,
      fun h ↦ ⟨h.2.trans hm.upper, hm.eq h.1 h.2⟩⟩
  rw [hs]

/-- A simple ground state in sector `k` forces every other sector
minimum to be at least one gap higher, including when the total
ground energy is specified in advance. -/
theorem le_cost_of_finrank_groundSpace_addNumberPotential_eq_one (hH : H.IsHermitian)
    (hb : H.BlockTriangular (fun σ ↦ (occupied σ).card))
    (he : ∀ j ≤ Fintype.card V, IsLeast {r : ℝ | Module.End.HasEigenvalue
      (toEuclideanLin (numberSector H j)) (r : ℂ)} (e j))
    (hk : k ≤ Fintype.card V) (f : ℕ → ℝ)
    (hg : IsGapped (addNumberPotential H f) (e k + f k) δ)
    (hr : Module.finrank ℂ (groundSpace (addNumberPotential H f) (e k + f k)) = 1)
    {j : ℕ} (hj : j ≤ Fintype.card V) (hne : j ≠ k) : e k + f k + δ ≤ e j + f j := by
  have ht := (isGapped_addNumberPotential_iff hH hb he hk f).mp hg j hj
  split at ht
  case isFalse => exact ht
  rename_i heq
  rw [finrank_groundSpace_addNumberPotential hH hb] at hr
  let r (i : ℕ) := Module.finrank ℂ (groundSpace (numberSector H i) (e k + f k - f i))
  have hp (i : ℕ) (hi : i ≤ Fintype.card V) (h : e i + f i = e k + f k) : 0 < r i := by
    unfold r
    rw [← h, add_sub_cancel_right]
    exact Module.finrank_pos_iff.mpr
      (Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp (he i hi).1))
  have hsum : ∑ i ∈ ({j, k} : Finset ℕ), r i ≤ 1 := by
    refine (sum_le_sum_of_subset ?_).trans_eq hr
    exact insert_subset (mem_range.mpr (by omega)) (singleton_subset_iff.mpr (mem_range.mpr
      (by omega)))
  rw [sum_pair hne] at hsum
  have hj' := hp j hj heq
  have hk' := hp k hk rfl
  omega

end ManyBody.Fermion
