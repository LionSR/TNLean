/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Probability.MTP2Kernel
import Mathlib.Tactic.LinearCombination

/-!
# Positivity of transverse transitions

A short Euler step for a nearest-level transition has nonnegative ordered
two-by-two minors. The lattice inequality survives tensoring with the identity
on the other spins, a change of coordinates, and the product limit for
the sum with a supermodular diagonal potential.

See `docs/new-results/ferromagnetic-mtp2-area-law.md`, §4.
-/

@[expose] public section

open Filter hiding map_inf map_sup
open Topology Matrix ProbabilityTheory
open scoped Kronecker

noncomputable section

namespace ManyBody.Ferromagnet

variable {n : ℕ}

/-- The rates of a transverse transition in the ordered basis.
The diagonal of the one-site term is included in the potential. -/
structure Transition (n : ℕ) where
  rate : Fin n → Fin n → ℝ
  nonneg : ∀ i j, 0 ≤ rate i j
  diag : ∀ i, rate i i = 0
  band : ∀ i j, rate i j ≠ 0 → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1

/-- Contribution to the negative Hamiltonian. -/
def Transition.matrix (K : Transition n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (K.rate i j : ℂ)

private theorem ordered_minor {M : Matrix (Fin n) (Fin n) ℂ}
    (hn : ∀ i j, 0 ≤ (M i j).re) (hu : ∀ i j, (M i j).re ≤ 1)
    (hd : ∀ i, (M i i).re = 1)
    (hband : ∀ i j, (M i j).re ≠ 0 → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
    (x y : Fin n × Fin n) (hxy : x.1 ≤ y.1) :
    (M x.1 x.2).re * (M y.1 y.2).re ≤
      (M (x ⊓ y).1 (x ⊓ y).2).re * (M (x ⊔ y).1 (x ⊔ y).2).re := by
  obtain ⟨i, l⟩ := x
  obtain ⟨j, k⟩ := y
  change i ≤ j at hxy
  change (M i l).re * (M j k).re ≤ (M (i ⊓ j) (l ⊓ k)).re * (M (i ⊔ j) (l ⊔ k)).re
  rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]
  rcases le_or_gt l k with hl | hl
  · rw [inf_eq_left.mpr hl, sup_eq_right.mpr hl]
  rw [inf_eq_right.mpr hl.le, sup_eq_left.mpr hl.le]
  rcases hxy.eq_or_lt with rfl | hij
  · exact (mul_comm _ _).le
  by_cases h : (M i l).re = 0
  · rw [h, zero_mul]
    exact mul_nonneg (hn _ _) (hn _ _)
  by_cases h' : (M j k).re = 0
  · rw [h', mul_zero]
    exact mul_nonneg (hn _ _) (hn _ _)
  have hil := (hband i l h).2
  have hjk := (hband j k h').1
  have hik : i = k := by omega
  have hjl : j = l := by omega
  subst k l
  rw [hd, hd]
  exact mul_le_mul (hu _ _) (hu _ _) (hn _ _) zero_le_one

/-- A sufficiently short time step has entries in the unit interval. -/
private theorem Transition.euler_le_one (K : Transition n) :
    ∀ᶠ s in 𝓝[≥] (0 : ℝ), ∀ i j, s * K.rate i j ≤ 1 := by
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  have h : Tendsto (fun s : ℝ ↦ s * K.rate i j) (𝓝[≥] 0) (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ ↦ s) (𝓝[≥] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.mul_const (K.rate i j)
  exact h.eventually (ge_mem_nhds zero_lt_one)

/-- The Euler kernels have the lattice property even for vanishing rates. -/
theorem Transition.euler (K : Transition n) :
    ∀ᶠ s in 𝓝[≥] (0 : ℝ), (1 + s • K.matrix).IsMTP2Kernel := by
  filter_upwards [K.euler_le_one, self_mem_nhdsWithin] with s hs hs₀
  let M := 1 + s • K.matrix
  have hM (i j : Fin n) : (M i j).re = if i = j then 1 else s * K.rate i j := by
    by_cases h : i = j <;> simp [M, matrix, h, K.diag]
  have hn (i j) : 0 ≤ (M i j).re := by
    rw [hM]
    split <;> [exact zero_le_one; exact mul_nonneg hs₀ (K.nonneg _ _)]
  have hu (i j) : (M i j).re ≤ 1 := by rw [hM]; split <;> [exact le_rfl; exact hs _ _]
  have hd (i) : (M i i).re = 1 := by simp [hM]
  have hb (i j : Fin n) (h : (M i j).re ≠ 0) :
      i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
    by_cases hij : i = j
    · omega
    · apply K.band
      intro he
      simp [hM, hij, he] at h
  refine ⟨fun i j ↦ ?_, fun _ ↦ hn _ _, fun x y ↦ ?_⟩
  · by_cases h : i = j <;> simp [matrix, h]
  · rcases le_total x.1 y.1 with h | h
    · exact ordered_minor hn hu hd hb x y h
    · rw [mul_comm, inf_comm, sup_comm]
      exact ordered_minor hn hu hd hb y x h

variable {Ω σ : Type*} [DistribLattice Ω] [DistribLattice σ] [DecidableEq σ]

/-- Express a single site and the remaining coordinates by an order isomorphism. -/
def Transition.onSite (K : Transition n) (e : Ω ≃o Fin n × σ) : Matrix Ω Ω ℂ :=
  (K.matrix ⊗ₖ (1 : Matrix σ σ ℂ)).submatrix e e

variable [Fintype Ω] [DecidableEq Ω]

/-- A local transverse term generates log-supermodular kernels. -/
theorem Transition.onSite_generates (K : Transition n) (e : Ω ≃o Fin n × σ) :
    (K.onSite e).GeneratesMTP2 := by
  apply generatesMTP2_of_euler
  filter_upwards [K.euler] with s hs
  have hI : (1 : Matrix σ σ ℂ).IsMTP2Kernel := by
    simpa using isMTP2Kernel_diagonal (d := fun _ : σ ↦ 1)
      ⟨fun _ ↦ zero_le_one, fun _ _ ↦ le_rfl⟩
  have he : 1 + s • K.onSite e =
      ((1 + s • K.matrix) ⊗ₖ (1 : Matrix σ σ ℂ)).submatrix e e := by
    rw [Matrix.add_kronecker, Matrix.one_kronecker_one, Matrix.smul_kronecker]
    apply Matrix.ext
    intro x y
    simp [onSite, Matrix.one_apply]
  rw [he]
  exact (hs.kronecker hI).submatrix e


omit [Fintype Ω] [DecidableEq Ω] in
/-- An increasing pair interaction with nonnegative coupling contributes
a supermodular summand to the negative diagonal energy. -/
theorem ferromagnetic_pair (f g : LatticeHom Ω ℝ) {J : ℝ} (hJ : 0 ≤ J) (x y : Ω) :
    J * (f x * g x) + J * (f y * g y) ≤
      J * (f (x ⊓ y) * g (x ⊓ y)) + J * (f (x ⊔ y) * g (x ⊔ y)) := by
  rw [← mul_add, ← mul_add, map_inf, map_inf, map_sup, map_sup]
  apply mul_le_mul_of_nonneg_left _ hJ
  rcases le_total (f x) (f y) with hf | hf <;> rcases le_total (g x) (g y) with hg | hg
  · rw [inf_eq_left.mpr hf, inf_eq_left.mpr hg, sup_eq_right.mpr hf, sup_eq_right.mpr hg]
  · rw [inf_eq_left.mpr hf, inf_eq_right.mpr hg, sup_eq_right.mpr hf, sup_eq_left.mpr hg]
    nlinarith [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg)]
  · rw [inf_eq_right.mpr hf, inf_eq_left.mpr hg, sup_eq_left.mpr hf, sup_eq_right.mpr hg]
    nlinarith [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg)]
  · rw [inf_eq_right.mpr hf, inf_eq_right.mpr hg, sup_eq_left.mpr hf, sup_eq_left.mpr hg,
      add_comm]

omit [Fintype Ω] [DecidableEq Ω] in
/-- Every unary field, of either sign, is modular on its ordered coordinate. -/
theorem unary_field {X : Type*} [LinearOrder X] (π : LatticeHom Ω X) (U : X → ℝ) (x y : Ω) :
    U (π x) + U (π y) = U (π (x ⊓ y)) + U (π (x ⊔ y)) := by
  rw [map_inf, map_sup]
  rcases le_total (π x) (π y) with h | h
  · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
  · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, add_comm]

/-- A transverse ferromagnet has a submodular diagonal energy and one-site
nearest-level transitions. Each order isomorphism singles out the active
coordinate of the corresponding term. Hermiticity is imposed on the physical
Hamiltonian separately. -/
def IsTransverseFerromagnet (H : Matrix Ω Ω ℂ) : Prop :=
  ∃ (d : Ω → ℝ) (_ : ∀ x y, d x + d y ≤ d (x ⊓ y) + d (x ⊔ y))
    (I : Type) (_ : Fintype I) (m : I → ℕ) (Y : I → Type)
    (_ : ∀ i, DistribLattice (Y i)) (_ : ∀ i, DecidableEq (Y i))
    (K : ∀ i, Transition (m i)) (e : ∀ i, Ω ≃o Fin (m i) × Y i),
    -H = diagonal (fun x ↦ (d x : ℂ)) + ∑ i, (K i).onSite (e i)

variable {H : Matrix Ω Ω ℂ}

omit [Fintype Ω] in
/-- Regrouping ordered coordinates preserves the model class. -/
theorem IsTransverseFerromagnet.submatrix {Ω' : Type*} [DistribLattice Ω']
    [DecidableEq Ω'] (h : IsTransverseFerromagnet H) (f : Ω' ≃o Ω) :
    IsTransverseFerromagnet (H.submatrix f f) := by
  obtain ⟨d, hd, I, _, m, Y, _, _, K, e, he⟩ := h
  refine ⟨d ∘ f, fun x y ↦ by simpa using hd (f x) (f y), I, ‹_›, m, Y,
    ‹_›, ‹_›, K, fun i ↦ f.trans (e i), ?_⟩
  apply Matrix.ext
  intro x y
  have he' := congrArg (fun M ↦ M (f x) (f y)) he
  simpa [Matrix.sum_apply, Transition.onSite, diagonal_apply, f.injective.eq_iff] using he'

/-- All nonnegative imaginary times give log-supermodular kernels. -/
theorem IsTransverseFerromagnet.generates (h : IsTransverseFerromagnet H) :
    (-H).GeneratesMTP2 := by
  obtain ⟨d, hd, I, _, m, Y, _, _, K, e, he⟩ := h
  rw [he]
  exact (generatesMTP2_diagonal hd).add
    (GeneratesMTP2.sum _ _ fun i _ ↦ (K i).onSite_generates (e i))

/-- The diagonal of the limiting projection inherits the order inequalities. -/
theorem IsTransverseFerromagnet.ground_mtp2 (h : IsTransverseFerromagnet H)
    (hH : H.IsHermitian) : IsMTP2 (fun x ↦ (groundProjection H x x).re) :=
  (h.generates.groundProjection hH).diag

end ManyBody.Ferromagnet
