/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.DependentBond.ProductFormNetwork
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
import QICLean.ManyBody.Sites.Twirl
import QICLean.ManyBody.Sites.Placement.Basic
import QICLean.Spectral.Projection.KernelProjection
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Exact tensor networks for Hamiltonians with commuting terms

Let the sites `v` carry finite-dimensional spaces and let the operators `W k` be supported on the
regions `T k`. An ordered product of the `W k`, applied to a product vector, is the contraction of a
network with a bond from `j` to `i ≠ j` whenever one region contains both. The dimension of this
bond is `(dim X j)^(2 c)`, where `c` is the number of regions that contain `j`. It depends on the
overlaps of the regions and not on the number of sites.

If the terms of a Hamiltonian commute, the evolution in imaginary time and the projection onto the
ground space are such products:

* for every `t`, the vector `exp (-t H) φ` of a product vector `φ` is a network with these bonds;
* if the terms are positive semidefinite and `H` has ground energy zero, such networks span the
  ground space, and a unique ground state is one of them.

For a degenerate ground space the source speaks of "the ground states"; the statement here is that
the networks span it.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, lines 561 and 597 of `Papers/2011.12127/TN-Review-main.tex`]
  (https://arxiv.org/abs/2011.12127)
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

universe u

namespace TNLean.Network

open DependentBondNetwork ManyBody

variable {V κ : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype κ]
variable {X : V → Type u} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {T : κ → Finset V}

/-- Two sites are related if one of the regions `T k` contains both. -/
def SharesRegion (T : κ → Finset V) (i j : V) : Prop := ∃ k, i ∈ T k ∧ j ∈ T k

open Classical in
/-- The vector `ψ` is the contraction of a network with a bond from `j` to `i` for all `i ≠ j` that
lie in a common region `T k`. The bond from `j` has dimension `(dim X j)^(2 c)`, where `c` is the
number of regions containing `j`. Source: arXiv:2011.12127, lines 561 and 597. -/
def IsOverlapNetworkState (T : κ → Finset V) (ψ : Config X → ℂ) : Prop :=
  ∃ (D : NearEdge (SharesRegion T) → Type u) (_ : ∀ e, Fintype (D e))
    (A : (v : V) → LocalConfig nearTail nearHead D v → X v → ℂ),
    network nearTail nearHead D A (fun _ => 1) = ψ ∧
    ∀ e, Fintype.card (D e) =
      Fintype.card (X (nearTail e)) ^ (2 * (Finset.univ.filter fun k => nearTail e ∈ T k).card)

omit [Nonempty V] [∀ v, DecidableEq (X v)] in
/-- An operator network applied to a product vector: contract the input at every site. -/
theorem operatorNetworkMatrix_mulVec_prod {E : Type*} [Fintype E] [DecidableEq E]
    {tail head : E → V} {D : E → Type*} [∀ e, Fintype (D e)]
    (A : (v : V) → LocalConfig tail head D v → X v × X v → ℂ)
    (B : (e : E) → Matrix (D e) (D e) ℂ) (f : (v : V) → X v → ℂ) :
    (operatorNetworkMatrix tail head D A B *ᵥ fun σ => ∏ v, f v (σ v)) =
      network tail head D (fun v η s => ∑ s', A v η (s, s') * f v s') B := by
  ext τ
  simp only [Matrix.mulVec, dotProduct, operatorNetworkMatrix, network, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [mul_assoc, Finset.prod_mul_distrib]

/-- **Ordered products of local operators.** Applied to a product vector, the product of operators
supported on the regions `T k`, one for each `k`, gives a network whose bond dimensions depend only
on the overlaps of the regions. Source: arXiv:2011.12127, line 597. -/
theorem isOverlapNetworkState_prod_mulVec {W : κ → Matrix (Config X) (Config X) ℂ}
    (hW : ∀ k, W k ∈ supportedOperators X (T k)) (f : (v : V) → X v → ℂ) :
    IsOverlapNetworkState T
      ((Finset.univ.toList.map W).prod *ᵥ fun σ => ∏ v, f v (σ v)) := by
  classical
  let c : κ → V := fun k => if h : (T k).Nonempty then h.choose else Classical.arbitrary V
  have hc (k : κ) (j : V) (hj : j ∈ T k) : SharesRegion T (c k) j := by
    have h : (T k).Nonempty := ⟨j, hj⟩
    exact ⟨k, by simpa only [c, dite_eq_left h] using h.choose_spec, hj⟩
  obtain ⟨P, hP⟩ := exists_productForm_list_prod_card_index W T c hc hW Finset.univ.toList
  refine ⟨fun e => P.Index (nearTail e), fun e => P.fintype _,
    fun v η s => ∑ s', productFormTensor P v η (s, s') * f v s', ?_, fun e => ?_⟩
  · have h := operatorNetworkMatrix_mulVec_prod (productFormTensor P) (fun _ => 1) f
    rw [operatorNetworkMatrix_productForm P] at h
    exact h.symm
  · rw [hP, ← Multiset.coe_countP, Finset.coe_toList, Multiset.countP_eq_card_filter]
    congr!

omit [∀ v, DecidableEq (X v)] in
/-- A multiple of a network is a network with the same bonds. -/
theorem IsOverlapNetworkState.smul {ψ : Config X → ℂ} (h : IsOverlapNetworkState T ψ) (a : ℂ) :
    IsOverlapNetworkState T (a • ψ) := by
  classical
  obtain ⟨D, hD, A, rfl, hcard⟩ := h
  let v₀ := Classical.arbitrary V
  refine ⟨D, hD, fun v η s => (if v = v₀ then a else 1) * A v η s, ?_, hcard⟩
  ext σ
  simp only [network, Finset.prod_mul_distrib, Fintype.prod_ite_eq', Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

/-- **Imaginary-time evolution with commuting terms.** For every `t`, the vector `exp (-t H) φ` of a
product vector `φ` is a network whose bond dimensions depend neither on `t` nor on the number of
sites. Source: arXiv:2011.12127, line 597. -/
theorem isOverlapNetworkState_exp_mulVec (Φ : Interaction X T)
    (hΦ : ∀ k l, Commute (Φ.term k) (Φ.term l)) (t : ℂ) (f : (v : V) → X v → ℂ) :
    IsOverlapNetworkState T
      (NormedSpace.exp (-t • Φ.hamiltonian) *ᵥ fun σ => ∏ v, f v (σ v)) := by
  have hexp (L : List κ) : NormedSpace.exp (L.map fun k => -t • Φ.term k).sum =
      (L.map fun k => NormedSpace.exp (-t • Φ.term k)).prod := by
    induction L with
    | nil => simp
    | cons k L ih =>
      rw [List.map_cons, List.sum_cons, Matrix.exp_add_of_commute, ih, List.map_cons,
        List.prod_cons]
      refine Commute.list_sum_right _ _ fun x hx => ?_
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
      exact ((hΦ k l).smul_left _).smul_right _
  have h := isOverlapNetworkState_prod_mulVec (T := T)
    (W := fun k => NormedSpace.exp (-t • Φ.term k))
    (fun k => exp_mem_supportedOperators ((supportedOperators X (T k)).smul_mem (Φ.mem k) _)) f
  rwa [← hexp, Finset.sum_map_toList, ← Finset.smul_sum] at h

omit [Nonempty V] in
/-- The product of the projections onto the kernels of commuting positive semidefinite terms fixes
exactly the ground space. -/
private theorem hamiltonian_mulVec_prod_kernelProjection (Φ : Interaction X T)
    (hpos : ∀ k, (Φ.term k).PosSemidef) (hΦ : ∀ k l, Commute (Φ.term k) (Φ.term l)) :
    (∀ φ, Φ.hamiltonian *ᵥ
      ((Finset.univ.toList.map fun k => (Φ.term k).kernelProjection).prod *ᵥ φ) = 0) ∧
    ∀ ψ, Φ.hamiltonian *ᵥ ψ = 0 →
      (Finset.univ.toList.map fun k => (Φ.term k).kernelProjection).prod *ᵥ ψ = ψ := by
  refine ⟨fun φ => ?_, fun ψ hψ => ?_⟩
  · rw [Φ.hamiltonian_mulVec_eq_zero_iff hpos]
    intro k
    have hk (L : List κ) (hL : k ∈ L) :
        Φ.term k * (L.map fun k => (Φ.term k).kernelProjection).prod = 0 := by
      induction L with
      | nil => cases hL
      | cons l L ih =>
        rw [List.map_cons, List.prod_cons, ← mul_assoc]
        obtain rfl | hL := List.mem_cons.mp hL
        · rw [Matrix.mul_kernelProjection_self (hpos k).isHermitian, zero_mul]
        · have hkl : Commute (Φ.term k) (Φ.term l).kernelProjection := ((hΦ l k).cfc_real _).symm
          rw [hkl.eq, mul_assoc, ih hL, mul_zero]
    rw [Matrix.mulVec_mulVec, hk _ (Finset.mem_toList.mpr (Finset.mem_univ k)), Matrix.zero_mulVec]
  · have h0 := (Φ.hamiltonian_mulVec_eq_zero_iff hpos).mp hψ
    generalize (Finset.univ : Finset κ).toList = L
    induction L with
    | nil => simp
    | cons l L ih =>
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih,
        (Matrix.kernelProjection_mulVec_eq_self_iff (hpos l).isHermitian).mpr (h0 l)]

/-- **Exact ground states of commuting frustration-free Hamiltonians.** If the terms are commuting
positive semidefinite matrices, the ground space `ker H` is spanned by networks whose bond
dimensions depend only on the overlaps of the supports. Source: arXiv:2011.12127, lines 561 and
597. -/
theorem span_isOverlapNetworkState_eq_ker (Φ : Interaction X T)
    (hpos : ∀ k, (Φ.term k).PosSemidef) (hΦ : ∀ k l, Commute (Φ.term k) (Φ.term l)) :
    Submodule.span ℂ {ψ : Config X → ℂ | Φ.hamiltonian *ᵥ ψ = 0 ∧ IsOverlapNetworkState T ψ} =
      LinearMap.ker Φ.hamiltonian.mulVecLin := by
  classical
  obtain ⟨h0, h1⟩ := hamiltonian_mulVec_prod_kernelProjection Φ hpos hΦ
  refine le_antisymm (Submodule.span_le.mpr fun ψ hψ => hψ.1) fun ψ hψ => ?_
  rw [← h1 ψ hψ, ← Finset.univ_sum_single ψ, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have hσ : (Pi.single σ (ψ σ) : Config X → ℂ) =
      ψ σ • fun τ => ∏ v, (Pi.single (σ v) 1 : X v → ℂ) (τ v) := by
    ext τ
    by_cases h : τ = σ
    · subst h; simp
    · obtain ⟨v, hv⟩ := Function.ne_iff.mp h
      rw [Pi.single_eq_of_ne h, Pi.smul_apply,
        Finset.prod_eq_zero (Finset.mem_univ v) (Pi.single_eq_of_ne hv _), smul_zero]
  rw [hσ, Matrix.mulVec_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h0 _, isOverlapNetworkState_prod_mulVec
    (fun k => cfc_mem_supportedOperators _ (Φ.mem k)) _⟩)

/-- A unique ground state of a commuting frustration-free Hamiltonian is a network whose bond
dimensions depend only on the overlaps of the supports. Source: arXiv:2011.12127, lines 561 and
597. -/
theorem isOverlapNetworkState_of_finrank_ker_eq_one (Φ : Interaction X T)
    (hpos : ∀ k, (Φ.term k).PosSemidef) (hΦ : ∀ k l, Commute (Φ.term k) (Φ.term l))
    (h1 : Module.finrank ℂ (LinearMap.ker Φ.hamiltonian.mulVecLin) = 1)
    {ψ : Config X → ℂ} (hψ : Φ.hamiltonian *ᵥ ψ = 0) : IsOverlapNetworkState T ψ := by
  have hspan := span_isOverlapNetworkState_eq_ker Φ hpos hΦ
  obtain ⟨χ, ⟨hχ, hnet⟩, hχ0⟩ : ∃ χ ∈ {χ : Config X → ℂ | Φ.hamiltonian *ᵥ χ = 0 ∧
      IsOverlapNetworkState T χ}, χ ≠ 0 := by
    by_contra! h
    rw [← hspan, Submodule.span_eq_bot.mpr h, finrank_bot] at h1
    exact zero_ne_one h1
  let χ' : LinearMap.ker Φ.hamiltonian.mulVecLin := ⟨χ, hχ⟩
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' χ'
    (fun h => hχ0 (congrArg Subtype.val h))).mp h1 ⟨ψ, hψ⟩
  have ha' : a • χ = ψ := congrArg Subtype.val ha
  exact ha' ▸ hnet.smul a

end TNLean.Network
