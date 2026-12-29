/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Swap.Series
public import TNLean.MPS.ParentHamiltonian.Gap.Swap.Reduction
public import QICLean.Spectral.Gap.EigenvalueGap

/-!
# Fixed vectors and scalar profiles for a swap Hamiltonian

A vector fixed by all swaps away from one site has translates indexed
by the possible positions of that site. Their sum is fixed by all swaps.
Pairing them with an eigenvector orthogonal to the fixed vectors gives
a mean-zero scalar profile with the same energy quotient, unless every
pairing vanishes.

This is the representation-theoretic step in the comparison of scalar
and quantum gaps under elimination of sites.
-/

@[expose] public section

noncomputable section

open Equiv
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace ManyBody.Swap

variable {V E : Type*} [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : Perm V →* E ≃ₗᵢ[ℂ] E)

/-- Vectors fixed by all transpositions of sites in `S`. -/
def fixedSpace (S : Finset V) : Submodule ℂ E where
  carrier := {x | ∀ i ∈ S, ∀ j ∈ S, ρ (swap i j) x = x}
  add_mem' := by
    intro x y hx hy i hi j hj
    rw [map_add, hx i hi j hj, hy i hi j hj]
  zero_mem' := fun _ _ _ _ ↦ map_zero _
  smul_mem' := by
    intro c x hx i hi j hj
    rw [map_smul, hx i hi j hj]

/-- The weighted sum of identity minus swap. For a spin singlet
Hamiltonian one uses half this operator. -/
def laplacian (G : List (Edge V)) : E →ₗ[ℂ] E :=
  (G.map fun e ↦ (e.weight : ℂ) •
    (LinearMap.id - (ρ (swap e.src e.dst)).toLinearEquiv.toLinearMap)).sum

theorem laplacian_cons_apply (e : Edge V) (G : List (Edge V)) (x : E) :
    laplacian ρ (e :: G) x =
      (e.weight : ℂ) • (x - ρ (swap e.src e.dst) x) + laplacian ρ G x := by
  simp [laplacian]

theorem isSymmetric_laplacian (G : List (Edge V)) : (laplacian ρ G).IsSymmetric := by
  induction G with
  | nil => intro x y; simp [laplacian]
  | cons e G ih =>
    intro x y
    rw [laplacian_cons_apply, laplacian_cons_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_sub_left,
      inner_sub_right, inner_swap, ih]

/-- The Dirichlet form of the weighted sum of swaps. -/
theorem laplacian_energy (G : List (Edge V)) (x : E) :
    2 * (⟪x, laplacian ρ G x⟫_ℂ).re = edgeSum G fun i j ↦ ‖x - ρ (swap i j) x‖ ^ 2 := by
  induction G with
  | nil => simp [laplacian, edgeSum]
  | cons e G ih =>
    rw [laplacian_cons_apply, inner_add_right, Complex.add_re, mul_add, ih, edgeSum_cons,
      inner_smul_right, inner_sub_right, Complex.re_ofReal_mul, Complex.sub_re,
      norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map, RCLike.re_to_complex,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re]
    ring

variable {S : Finset V} {G : List (Edge V)} {v : V} {x u : E}

theorem fixedSpace_le_ker (hs : SupportedOn G S) :
    fixedSpace ρ S ≤ LinearMap.ker (laplacian ρ G) := by
  intro y hy
  rw [LinearMap.mem_ker]
  induction G with
  | nil => simp [laplacian]
  | cons e G ih =>
    obtain ⟨⟨ha, hb⟩, h⟩ := supportedOn_cons.mp hs
    rw [laplacian_cons_apply, hy _ ha _ hb, sub_self, smul_zero, zero_add, ih h]

variable {ρ}

private theorem orbit_swap (hu : u ∈ fixedSpace ρ S)
    {i a b : V} (hi : i ∈ insert v S) (ha : a ∈ insert v S) (hb : b ∈ insert v S) :
    ρ (swap a b) (ρ (swap v i) u) = ρ (swap v (swap a b i)) u := by
  have left (a b : V) (ha : a ∈ insert v S) (hb : b ∈ insert v S) :
      ρ (swap a b) (ρ (swap v a) u) = ρ (swap v b) u := by
    by_cases hva : v = a
    · subst a
      rw [show swap v v = (1 : Perm V) from swap_self v, map_one]
      rfl
    by_cases hvb : v = b
    · subst b
      rw [swap_comm a v]
      change (ρ (swap v a) * ρ (swap v a)) u = _
      rw [← map_mul, swap_mul_self, show swap v v = (1 : Perm V) from swap_self v]
    have hx := hu a ((Finset.mem_insert.mp ha).resolve_left (Ne.symm hva))
      b ((Finset.mem_insert.mp hb).resolve_left (Ne.symm hvb))
    change (ρ (swap a b) * ρ (swap v a)) u = _
    rw [← map_mul, mul_swap_eq_swap_mul, swap_apply_left, swap_apply_of_ne_of_ne hva hvb,
      map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hx]
  by_cases hia : i = a
  · subst i
    rw [swap_apply_left]
    exact left _ _ ha hb
  by_cases hib : i = b
  · subst i
    rw [swap_apply_right, swap_comm a b]
    exact left _ _ hb ha
  have hm (j : V) (hj : j ∈ insert v S) (hne : i ≠ j) : swap v i j ∈ S := by
    rw [swap_apply_def]
    split_ifs <;> simp_all only [Finset.mem_insert] <;> grind
  change (ρ (swap a b) * ρ (swap v i)) u = _
  rw [← map_mul, swap_mul_eq_mul_swap, swap_inv, map_mul, LinearIsometryEquiv.coe_mul,
    Function.comp_apply, hu _ (hm a ha hia) _ (hm b hb hib), swap_apply_of_ne_of_ne hia hib]

private theorem sum_orbit_mem (hu : u ∈ fixedSpace ρ S) :
    ∑ i ∈ insert v S, ρ (swap v i) u ∈ fixedSpace ρ (insert v S) := by
  intro a ha b hb
  rw [map_sum]
  apply Finset.sum_equiv (swap a b) _ (fun _ hi ↦ orbit_swap hu hi ha hb)
  intro i
  rw [swap_apply_def]
  split_ifs <;> simp_all

private theorem sum_pair (f : V → ℂ) {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ∑ i ∈ S, conj (f i) * (f i - f (swap a b i)) = (‖f a - f b‖ ^ 2 : ℝ) := by
  by_cases hab : a = b
  · simp [hab]
  have hp : ({a, b} : Finset V) ⊆ S := by simp [Finset.insert_subset_iff, ha, hb]
  rw [← Finset.sum_subset hp, Finset.sum_pair hab, swap_apply_left, swap_apply_right,
    Complex.ofReal_pow, ← Complex.conj_mul', map_sub]
  · ring
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [swap_apply_of_ne_of_ne hi.1 hi.2, sub_self, mul_zero]

private theorem orbit_energy (hs : SupportedOn G (insert v S)) (hu : u ∈ fixedSpace ρ S)
    (x : E) :
    (∑ i ∈ insert v S, conj ⟪ρ (swap v i) u, x⟫_ℂ *
      ⟪ρ (swap v i) u, laplacian ρ G x⟫_ℂ) =
      (edgeSum G (fun i j ↦ ‖⟪ρ (swap v i) u, x⟫_ℂ - ⟪ρ (swap v j) u, x⟫_ℂ‖ ^ 2) : ℂ) := by
  induction G with
  | nil => simp [laplacian, edgeSum]
  | cons e G ih =>
    obtain ⟨⟨ha, hb⟩, h⟩ := supportedOn_cons.mp hs
    let f (i : V) := ⟪ρ (swap v i) u, x⟫_ℂ
    simp only [laplacian_cons_apply, inner_add_right, mul_add, Finset.sum_add_distrib, ih h,
      edgeSum_cons, Complex.ofReal_add, Complex.ofReal_mul]
    congr 1
    rw [← sum_pair f ha hb, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_right, inner_sub_right, ← inner_swap, orbit_swap hu hi ha hb, mul_left_comm]

/-- An eigenvector orthogonal to the fixed space on `insert v S` either
obeys the scalar gap bound or remains orthogonal to the fixed space
after `v` is removed. -/
theorem le_eigenvalue_or_orthogonal {δ μ : ℝ} (hs : SupportedOn G (insert v S))
    (hδ : 0 ≤ δ) (hp : HasPoincareBound G (insert v S) δ)
    (hx : x ∈ (fixedSpace ρ (insert v S))ᗮ) (he : laplacian ρ G x = (μ : ℂ) • x) :
    δ ≤ μ ∨ x ∈ (fixedSpace ρ S)ᗮ := by
  by_cases h : x ∈ (fixedSpace ρ S)ᗮ
  · exact Or.inr h
  left
  rw [Submodule.mem_orthogonal] at h
  push Not at h
  obtain ⟨y, hy, hne⟩ := h
  let f (i : V) := ⟪ρ (swap v i) y, x⟫_ℂ
  have hf : ∑ i ∈ insert v S, f i = 0 := by
    unfold f
    rw [← sum_inner]
    exact hx _ (sum_orbit_mem hy)
  have hpos : 0 < ∑ i ∈ insert v S, ‖f i‖ ^ 2 := by
    apply Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
    refine ⟨v, Finset.mem_insert_self .., ?_⟩
    have hv : f v = ⟪y, x⟫_ℂ := by
      unfold f
      rw [show swap v v = (1 : Perm V) from swap_self v, map_one]
      rfl
    rw [hv]
    exact pow_pos (norm_pos_iff.mpr hne) _
  apply le_of_mul_le_mul_right _ hpos
  refine (hp.of_sum_eq_zero hδ hf).trans_eq ?_
  apply Complex.ofReal_injective
  rw [← orbit_energy hs hy x, he, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]

end ManyBody.Swap
