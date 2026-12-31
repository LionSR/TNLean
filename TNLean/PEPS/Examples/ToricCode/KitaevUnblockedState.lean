/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.ToricCode.Basic
public import TNLean.PEPS.Examples.ToricCode.KitaevCheckerboardBlocking
public import TNLean.PEPS.Injectivity.Regular.RegularSiteGram
public import TNLean.Algebra.QubitBasics

/-!
# The unblocked network of Kitaev's code state

The network of arXiv:1001.3807, Section 7, "Kitaev's code state", has one elementary tensor on
every spin of the torus and one binary bond between spins that follow one another around a vertex.
Its state is a ground state of Kitaev's Hamiltonian. The elementary tensor is invariant under
flipping all four legs, but it has additional sign symmetries on pairs of legs and is not injective
on the invariant space.

The spins are the edges of the square lattice, as in `ManyBody.ToricCode`: the plaquettes `p_B` of
the source are the vertices and the plaquettes `p_A` are the faces.

## Main results

* `TNLean.PEPS.not_isGInjective_kitaevElementaryMap`
* `TNLean.PEPS.hamiltonian_mulVec_kitaevNetworkState`
* `TNLean.PEPS.kitaevNetworkState_ne_zero`

## References

* Schuch, Cirac and Pérez-García, arXiv:1001.3807, lines 2625–2754.
-/

@[expose] public section

open ManyBody ManyBody.ToricCode Matrix

namespace TNLean.PEPS

/-! ### The elementary tensor -/

/-- The elementary tensor is invariant under flipping all four legs. Source: arXiv:1001.3807,
lines 2744–2751. -/
theorem kitaevElementaryTensor_add_one (turned : Bool) (η : Fin 4 → KitaevBit) (s : KitaevBit) :
    kitaevElementaryTensor turned (η + 1) s = kitaevElementaryTensor turned η s := by
  have h : η 0 + 1 + (η 2 + 1) = η 0 + η 2 := by
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  simp only [kitaevElementaryTensor, Pi.add_apply, Pi.one_apply, add_left_inj, h]

/-- The additional sign symmetries of the elementary tensor: the product of the signs of two legs
at the same vertex acts trivially. Source: arXiv:1001.3807, lines 2744–2752. -/
theorem bitSign_mul_kitaevElementaryTensor (turned : Bool) (η : Fin 4 → KitaevBit)
    (s : KitaevBit) :
    Fin.bitSign (η 0 + η (if turned then 3 else 1)) * kitaevElementaryTensor turned η s =
        kitaevElementaryTensor turned η s ∧
      Fin.bitSign (η 2 + η (if turned then 1 else 3)) * kitaevElementaryTensor turned η s =
        kitaevElementaryTensor turned η s := by
  cases turned <;> simp only [kitaevElementaryTensor, Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> split_ifs with h <;>
    first
    | rw [mul_zero]
    | simp [← h.1.1, ← h.1.2, CharTwo.add_self_eq_zero]

/-- The elementary tensor as a map from the four virtual legs to the spin. -/
noncomputable def kitaevElementaryMap (turned : Bool) :
    ((Fin 4 → Multiplicative KitaevBit) → ℂ) →ₗ[ℂ] (KitaevBit → ℂ) :=
  (of fun (s : KitaevBit) (η : Fin 4 → Multiplicative KitaevBit) ↦
    kitaevElementaryTensor turned (fun i ↦ (η i).toAdd) s).mulVecLin

/-- The elementary tensor is invariant under the group `ℤ₂` acting on all four legs. Source:
arXiv:1001.3807, lines 2744–2751. -/
theorem kitaevElementaryMap_comp_regularLegRepresentation (turned : Bool)
    (g : Multiplicative KitaevBit) :
    kitaevElementaryMap turned ∘ₗ regularLegRepresentation (Fin 4) g =
      kitaevElementaryMap turned := by
  refine LinearMap.ext fun x ↦ funext fun s ↦ ?_
  change ∑ η, _ * regularLegRepresentation (Fin 4) g x η = ∑ η, _ * x η
  simp only [regularLegRepresentation_apply]
  refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun η ↦ ?_
  congr 1
  have hg : g⁻¹ = 1 ∨ g⁻¹ = Multiplicative.ofAdd 1 := by
    generalize g⁻¹ = a; revert a; decide
  rcases hg with h | h
  · simp [h]
  · have e : (fun i ↦ (MulAction.toPerm g⁻¹ η i).toAdd) = (fun i ↦ (η i).toAdd) + 1 := by
      funext i
      rw [MulAction.toPerm_apply, Pi.smul_apply, h, smul_eq_mul, toAdd_mul, toAdd_ofAdd, add_comm]
      rfl
    simp only [of_apply, e, kitaevElementaryTensor_add_one]

/-- **The elementary tensor is not `ℤ₂`-injective**: a nonzero invariant boundary vector is mapped
to zero. Source: arXiv:1001.3807, lines 2750–2752. -/
theorem not_isGInjective_kitaevElementaryMap (turned : Bool) :
    ¬ IsGInjective (regularLegRepresentation (G := Multiplicative KitaevBit) (Fin 4))
      (kitaevElementaryMap turned) := fun hT ↦ by
  let j : Fin 4 := if turned then 3 else 1
  let v : (Fin 4 → Multiplicative KitaevBit) → ℂ := fun η ↦ if η 0 = η j then 0 else 1
  have hv : v = 0 := by
    refine hT.injOn_invariants v (fun g ↦ funext fun η ↦ ?_) (funext fun s ↦ ?_)
    · simp [regularLegRepresentation_apply, v]
    · change ∑ η : Fin 4 → Multiplicative KitaevBit,
        kitaevElementaryTensor turned (fun i ↦ (η i).toAdd) s * v η = 0
      refine Finset.sum_eq_zero fun η _ ↦ ?_
      cases turned <;> simp +contextual [kitaevElementaryTensor, v, j]
  have hj : j ≠ 0 := by cases turned <;> decide
  simpa [v, hj] using congrFun hv (Function.update 1 0 (Multiplicative.ofAdd 1))

/-! ### The network on the torus -/

variable {L : ℕ} [NeZero L]

/-- **The state of the unblocked network.** The bond `η s i` joins two consecutive edges at the
vertex `s`, with `i = 0, 1, 2, 3` for the corners north-east, north-west, south-west and
south-east. Every edge carries one elementary tensor. Source: arXiv:1001.3807,
`eq:ex:kitaev-tens`, lines 2690–2748. -/
noncomputable def kitaevNetworkState (L : ℕ) [NeZero L] (σ : Qubit L → ZMod 2) : ℂ :=
  ∑ η : ZMod L × ZMod L → Fin 4 → KitaevBit, ∏ y : ZMod L × ZMod L,
    kitaevElementaryTensor true
        ![η y 0, η (y.1 + 1, y.2) 1, η (y.1 + 1, y.2) 2, η y 3] (σ (y, 0)) *
      kitaevElementaryTensor false
        ![η (y.1, y.2 + 1) 2, η (y.1, y.2 + 1) 3, η y 0, η y 1] (σ (y, 1))

/-- The bonds at a vertex are equal, and the network sums over all sets of vertices whose stars
add up to the configuration of the spins. -/
theorem kitaevNetworkState_apply (σ : Qubit L → ZMod 2) :
    kitaevNetworkState L σ =
      ∑ c : ZMod L × ZMod L → ZMod 2, if σ = ∑ s, c s • star s then 1 else 0 := by
  classical
  have hterm (η : ZMod L × ZMod L → Fin 4 → KitaevBit) : (∏ y : ZMod L × ZMod L,
      kitaevElementaryTensor true
          ![η y 0, η (y.1 + 1, y.2) 1, η (y.1 + 1, y.2) 2, η y 3] (σ (y, 0)) *
        kitaevElementaryTensor false
          ![η (y.1, y.2 + 1) 2, η (y.1, y.2 + 1) 3, η y 0, η y 1] (σ (y, 1))) =
      if (∀ s i, η s i = η s 0) ∧ σ = ∑ s, η s 0 • star s then 1 else 0 := by
    simp only [kitaevElementaryTensor, ite_true, Bool.false_eq_true, ite_false, ← ite_and,
      mul_ite, mul_one, mul_zero, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ,
      true_imp_iff]
    refine if_congr ?_ rfl rfl
    have hσ : σ = ∑ s, η s 0 • star s ↔ ∀ y, σ (y, 0) = η y 0 + η (y.1 + 1, y.2) 0 ∧
        σ (y, 1) = η y 0 + η (y.1, y.2 + 1) 0 := by
      refine ⟨fun h y ↦ ?_, fun h ↦ funext fun ⟨y, i⟩ ↦ ?_⟩
      · have := sum_smul_star_apply (fun s ↦ η s 0) y
        exact ⟨(congrFun h _).trans this.1, (congrFun h _).trans this.2⟩
      · have := sum_smul_star_apply (fun s ↦ η s 0) y
        fin_cases i
        · exact (h y).1.trans this.1.symm
        · exact (h y).2.trans this.2.symm
    rw [hσ]
    simp only [cons_val]
    constructor
    · intro h
      have h01 y : η y 0 = η y 1 := (h y).1.1.2
      have h03 y : η y 0 = η y 3 := (h y).2.1.1
      have h12 y : η y 2 = η y 1 := by simpa using (h (y.1 - 1, y.2)).2.1.2
      refine ⟨fun s i ↦ ?_, fun y ↦ ⟨?_, ?_⟩⟩
      · fin_cases i
        · rfl
        · exact (h01 s).symm
        · exact (h12 s).trans (h01 s).symm
        · exact (h03 s).symm
      · rw [(h y).2.2, h12, ← h01]
      · rw [(h y).1.2, h12, ← h01, add_comm]
    · rintro ⟨h, h'⟩ y
      simp [h _ 1, h _ 2, h _ 3, h' y, add_comm]
  unfold kitaevNetworkState
  simp only [hterm]
  symm
  refine Finset.sum_of_injOn (fun c s _ ↦ c s) (fun c _ c' _ h ↦ funext fun s ↦ ?_)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) (fun η _ hη ↦ ?_) fun c _ ↦ by simp
  · exact congrFun (congrFun h s) 0
  · refine ite_eq_right fun h ↦ hη ⟨fun s ↦ η s 0, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    exact funext fun s ↦ funext fun i ↦ (h.1 s i).symm

/-- The state of the network is nonzero: the amplitude of `|0, …, 0⟩` is positive. -/
theorem kitaevNetworkState_ne_zero : kitaevNetworkState L ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0
  rw [kitaevNetworkState_apply, Finset.sum_boole, Pi.zero_apply, Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 (Finset.mem_univ 0) (by simp)

/-- The network state is invariant under every star operator. -/
theorem starOperator_mulVec_kitaevNetworkState (s : ZMod L × ZMod L) :
    starOperator s *ᵥ kitaevNetworkState L = kitaevNetworkState L := by
  ext σ
  have hself (a : Qubit L → ZMod 2) : a + a = 0 := funext fun v ↦ CharTwo.add_self_eq_zero (a v)
  have h (τ : Qubit L → ZMod 2) : σ = τ + star s ↔ τ = σ + star s := by
    constructor <;> rintro rfl <;> rw [add_assoc, hself, add_zero]
  change ∑ τ, starOperator s σ τ * _ = _
  simp only [starOperator, pauliString_apply, zero_dotProduct, bitSign_zero,
    ite_mul, one_mul, zero_mul, h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [kitaevNetworkState_apply, kitaevNetworkState_apply]
  refine Fintype.sum_equiv (Equiv.addRight (Pi.single s (1 : ZMod 2))) _ _ fun c ↦
    if_congr ?_ rfl rfl
  have hc : ∑ t, (c + Pi.single s (1 : ZMod 2) : ZMod L × ZMod L → ZMod 2) t • ToricCode.star t =
      ∑ t, c t • ToricCode.star t + ToricCode.star s := by
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply]
  rw [Equiv.coe_addRight, hc]
  constructor
  · intro e
    rw [← e, add_assoc, hself, add_zero]
  · rintro rfl
    rw [add_assoc, hself, add_zero]

/-- The network state is invariant under every plaquette operator. -/
theorem plaquetteOperator_mulVec_kitaevNetworkState (p : ZMod L × ZMod L) :
    plaquetteOperator p *ᵥ kitaevNetworkState L = kitaevNetworkState L := by
  ext σ
  change ∑ τ, plaquetteOperator p σ τ * _ = _
  simp only [plaquetteOperator, pauliString_apply, add_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [kitaevNetworkState_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs with h
  · have h0 : plaquette p ⬝ᵥ σ = 0 := by
      rw [h, dotProduct_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [dotProduct_smul, dotProduct_comm, star_dotProduct_plaquette, smul_zero]
    rw [h0, bitSign_zero, one_mul]
  · rw [mul_zero]

/-- **The network state is a ground state of Kitaev's Hamiltonian**: it is annihilated by every
term of this sum of projections. Source: arXiv:1001.3807, lines 2668–2748. -/
theorem hamiltonian_mulVec_kitaevNetworkState :
    ToricCode.hamiltonian L *ᵥ kitaevNetworkState L = 0 := by
  rw [ToricCode.hamiltonian, add_mulVec, sum_mulVec, sum_mulVec]
  simp [smul_mulVec, sub_mulVec, starOperator_mulVec_kitaevNetworkState,
    plaquetteOperator_mulVec_kitaevNetworkState]

end TNLean.PEPS
