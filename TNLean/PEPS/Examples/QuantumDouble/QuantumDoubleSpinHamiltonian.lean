/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleGlobalRenormalization
import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleTorusKernel

/-!
# The Hamiltonian of the double models on the original spins

The double model of a finite group `G` has one spin with basis `G` on every vertex of a square
lattice with a checkerboard of A and B plaquettes (arXiv:1001.3807, Section 7, "The double
models"). Every spin carries an arrow from one of its B plaquettes to the other. An A plaquette
asks that the product of its four spins along the arrows is the identity. A B plaquette averages
over the multiplications of its four spins, from the left if the arrow points away from it and by
the inverse from the right if the arrow points towards it.

On the torus with periods `2w` and `2h` the checkerboard is divided into the `2 × 2` blocks around
one half of the A plaquettes. Grouping the spins of a block and inverting them takes the terms of
this Hamiltonian to the terms of `quantumDoubleKHamiltonian`, one by one. Hence the terms are
commuting projections, and the ground space is spanned by the closures of the network of
elementary tensors.

In the figure of the source the arrows run counterclockwise around one half of the A plaquettes and
clockwise around the other half. The blocks here surround the counterclockwise ones, as for the
network `quantumDoublePeriodicElementaryClosure`; the tensor `K` of the source is written for
clockwise arrows, which accounts for the inversion of the spins.

**Local fix (normalization):** the factor `|G|⁻¹` is missing in the source; see
`docs/paper-gaps/scp10_quantum_double_local_hamiltonian.tex`.
**Scope restriction (`3 ≤ w, h`):** both periods of the lattice of spins are at least six, inherited
from the blocked lattice; see the same note.

## Main results

* `TNLean.PEPS.reindex_quantumDoubleSpinHamiltonian`
* `TNLean.PEPS.isStarProjection_quantumDoubleSpinTerm`, `TNLean.PEPS.commute_quantumDoubleSpinTerm`
* `TNLean.PEPS.ker_quantumDoubleSpinHamiltonian`
* `TNLean.PEPS.quantumDoubleSpinHamiltonian_mulVec_network`

## References

* Schuch, Cirac and Pérez-García, arXiv:1001.3807, Figure `fig:ex:kitaev-lattice` and
  lines 2858–2894.
-/

@[expose] public section

open Matrix

noncomputable section

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]

local notation "TV" => TorusVertex width height
local notation "FV" => TorusVertex (width * 2) (height * 2)
local notation "corner" => quantumDoublePeriodicCorner (width := width) (height := height)
local notation "tile" => kitaevPeriodicTilingEquiv (width := width) (height := height)

/-! ### Arrows and plaquettes

A plaquette is named by its lower left vertex. The corner type of a vertex is its position in the
block that contains it: `0, 1, 2, 3` for north-east, south-east, south-west and north-west. The
plaquettes at vertices of type `2` and `0` are the A plaquettes inside and between the blocks, and
those of type `1` and `3` are the B plaquettes. -/

/-- The B plaquette where the arrow at a vertex starts. The arrows run counterclockwise around the
blocks. Source: arXiv:1001.3807, Figure `fig:ex:kitaev-lattice`. -/
def quantumDoubleArrowTail (v : FV) : FV :=
  match corner v with
  | 0 => (v.1, v.2 - 1)
  | 1 => (v.1 - 1, v.2 - 1)
  | 2 => (v.1 - 1, v.2)
  | 3 => v

/-- The B plaquette where the arrow at a vertex ends. Source: arXiv:1001.3807, Figure
`fig:ex:kitaev-lattice`. -/
def quantumDoubleArrowHead (v : FV) : FV :=
  match corner v with
  | 0 => (v.1 - 1, v.2)
  | 1 => v
  | 2 => (v.1, v.2 - 1)
  | 3 => (v.1 - 1, v.2 - 1)

theorem quantumDoublePeriodicCorner_tile (q : TV × Fin 4) : corner (tile q) = q.2 := by
  simp [quantumDoublePeriodicCorner]

theorem quantumDoubleArrowTail_tile (v : TV) :
    quantumDoubleArrowTail (tile (v, 0)) = tile (v, 1) ∧
      quantumDoubleArrowTail (tile (v, 1)) = tile ((v.1, v.2 - 1), 3) ∧
      quantumDoubleArrowTail (tile (v, 2)) = tile ((v.1 - 1, v.2), 1) ∧
      quantumDoubleArrowTail (tile (v, 3)) = tile (v, 3) := by
  simp only [quantumDoubleArrowTail, quantumDoublePeriodicCorner_tile]
  refine ⟨(kitaevPeriodicTilingEquiv_down (v, 0)).symm, ?_,
    (kitaevPeriodicTilingEquiv_left (v, 2)).symm, trivial⟩
  have h1 := kitaevPeriodicTilingEquiv_down (v, 1)
  have h2 := kitaevPeriodicTilingEquiv_left (kitaevTiledDown (v, 1))
  rw [h1] at h2
  exact h2.symm

theorem quantumDoubleArrowHead_tile (v : TV) :
    quantumDoubleArrowHead (tile (v, 0)) = tile (v, 3) ∧
      quantumDoubleArrowHead (tile (v, 1)) = tile (v, 1) ∧
      quantumDoubleArrowHead (tile (v, 2)) = tile ((v.1, v.2 - 1), 3) ∧
      quantumDoubleArrowHead (tile (v, 3)) = tile ((v.1 - 1, v.2), 1) := by
  simp only [quantumDoubleArrowHead, quantumDoublePeriodicCorner_tile]
  refine ⟨(kitaevPeriodicTilingEquiv_left (v, 0)).symm, trivial,
    (kitaevPeriodicTilingEquiv_down (v, 2)).symm, ?_⟩
  have h1 := kitaevPeriodicTilingEquiv_down (v, 3)
  have h2 := kitaevPeriodicTilingEquiv_left (kitaevTiledDown (v, 3))
  rw [h1] at h2
  exact h2.symm

/-! ### The terms -/

variable {G : Type*} [Group G]

/-- The product of the four spins around an A plaquette in the order of the arrows: from the
north-west corner counterclockwise around a block, and from the north-east corner clockwise between
the blocks. Source: arXiv:1001.3807, lines 2864–2869. -/
def quantumDoubleSpinHolonomy (p : FV) (x : FV → G) : G :=
  if corner p = 2 then
    x (p.1, p.2 + 1) * x p * x (p.1 + 1, p.2) * x (p.1 + 1, p.2 + 1)
  else x (p.1 + 1, p.2 + 1) * x (p.1 + 1, p.2) * x p * x (p.1, p.2 + 1)

/-- The action `U_s` of a B plaquette: `L_s` on the spins whose arrow points away from it and `R_s`
on the spins whose arrow points towards it. Source: arXiv:1001.3807, lines 2870–2878. -/
def quantumDoubleSpinAction (p : FV) : G →* Equiv.Perm (FV → G) where
  toFun s :=
    { toFun x v := (if quantumDoubleArrowTail v = p then s else 1) * x v *
        (if quantumDoubleArrowHead v = p then s else 1)⁻¹
      invFun x v := (if quantumDoubleArrowTail v = p then s else 1)⁻¹ * x v *
        (if quantumDoubleArrowHead v = p then s else 1)
      left_inv x := by funext v; dsimp only; group
      right_inv x := by funext v; dsimp only; group }
  map_one' := by ext x v; simp
  map_mul' s t := by
    ext x v
    simp only [Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
    split_ifs <;> simp [mul_assoc]

variable [Fintype G] [DecidableEq G]

/-- The term of the Hamiltonian at a plaquette. Source: arXiv:1001.3807, lines 2864–2882, with the
factor `|G|⁻¹`. -/
def quantumDoubleSpinTerm (p : FV) : Matrix (FV → G) (FV → G) ℂ :=
  if corner p = 0 ∨ corner p = 2 then
    1 - diagonal fun x ↦ if quantumDoubleSpinHolonomy p x = 1 then 1 else 0
  else 1 - (Fintype.card G : ℂ)⁻¹ • ∑ s, permMatrixHom (quantumDoubleSpinAction p s)

/-- **The Hamiltonian of the double model** on the torus with periods `2w` and `2h`: the sum of the
terms of all plaquettes. Source: arXiv:1001.3807, lines 2858–2882. -/
def quantumDoubleSpinHamiltonian (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (width height : ℕ) [NeZero width] [NeZero height] :
    Matrix (TorusVertex (width * 2) (height * 2) → G)
      (TorusVertex (width * 2) (height * 2) → G) ℂ :=
  ∑ p, quantumDoubleSpinTerm p

/-! ### Comparison with the blocked lattice -/

local notation "Φ" => quantumDoubleGlobalToKEquiv (width := width) (height := height) (G := G)

private theorem reindex_one_sub_diagonal {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (e : X ≃ Y) (P : X → Prop) (Q : Y → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q (e x)) :
    reindex e e (1 - diagonal fun x ↦ if P x then (1 : ℂ) else 0) =
      1 - diagonal fun y ↦ if Q y then (1 : ℂ) else 0 := by
  ext i j
  simp only [reindex_apply, submatrix_apply, Matrix.sub_apply, Matrix.one_apply, diagonal_apply,
    h, Equiv.apply_symm_apply, e.symm.injective.eq_iff]

private theorem permMatrixHom_apply' {Z : Type*} [Fintype Z] [DecidableEq Z] (ρ : Equiv.Perm Z)
    (i j : Z) : (permMatrixHom ρ : Matrix Z Z ℂ) i j = if i = ρ j then 1 else 0 := by
  change (ρ⁻¹.permMatrix ℂ) i j = _
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_some_iff, Equiv.Perm.inv_eq_iff_eq]

private theorem reindex_permMatrixHom {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (e : X ≃ Y) (σ : Equiv.Perm X) (τ : Equiv.Perm Y)
    (h : ∀ x, e (σ x) = τ (e x)) :
    reindex e e (permMatrixHom σ : Matrix X X ℂ) = permMatrixHom τ := by
  ext i j
  rw [reindex_apply, submatrix_apply, permMatrixHom_apply', permMatrixHom_apply']
  refine if_congr ?_ rfl rfl
  rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]

omit [Fintype G] [DecidableEq G] in
private theorem toK_apply (x : FV → G) (v : TV) :
    Φ x v = ((x (tile (v, 0)))⁻¹, (x (tile (v, 1)))⁻¹, (x (tile (v, 2)))⁻¹,
      (x (tile (v, 3)))⁻¹) := rfl

variable [Fact (2 < width)] [Fact (2 < height)]

omit [Fact (2 < width)] [Fact (2 < height)] in
/-- The A plaquette inside a block becomes the single-site term. -/
theorem reindex_quantumDoubleSpinTerm_two (v : TV) :
    reindex Φ Φ (quantumDoubleSpinTerm (tile (v, 2))) = quantumDoubleKLatticeLocalTerm v := by
  rw [quantumDoubleSpinTerm, ite_eq_left (by simp [quantumDoublePeriodicCorner_tile])]
  refine reindex_one_sub_diagonal _ _ _ fun x ↦ ?_
  have h1 := kitaevPeriodicTilingEquiv_up (v, 2)
  have h2 := kitaevPeriodicTilingEquiv_right (v, 2)
  have h3 := kitaevPeriodicTilingEquiv_right (v, 3)
  simp only [kitaevTiledUp, kitaevTiledRight, cons_val] at h1 h2 h3
  rw [h1] at h3
  rw [quantumDoubleSpinHolonomy, ite_eq_left (quantumDoublePeriodicCorner_tile _), ← h1, ← h2,
    ← h3, ← inv_eq_one]
  simp [quantumDoubleKHolonomy, toK_apply, mul_assoc]

omit [Fact (2 < width)] [Fact (2 < height)] in
/-- The A plaquette between four blocks becomes the four-site term. -/
theorem reindex_quantumDoubleSpinTerm_zero (v : TV) :
    reindex Φ Φ (quantumDoubleSpinTerm (tile (v, 0))) = quantumDoubleKLatticePlaquetteTerm v := by
  rw [quantumDoubleSpinTerm, ite_eq_left (by simp [quantumDoublePeriodicCorner_tile])]
  refine reindex_one_sub_diagonal _ _ _ fun x ↦ ?_
  have h1 := kitaevPeriodicTilingEquiv_up (v, 0)
  have h2 := kitaevPeriodicTilingEquiv_right (v, 0)
  have h3 := kitaevPeriodicTilingEquiv_right ((v.1, v.2 + 1), 1)
  simp only [kitaevTiledUp, kitaevTiledRight, cons_val] at h1 h2 h3
  rw [h1] at h3
  rw [quantumDoubleSpinHolonomy, ite_eq_right (by simp [quantumDoublePeriodicCorner_tile]), ← h1,
    ← h2, ← h3, ← inv_eq_one]
  simp [quantumDoubleKLatticePlaquetteHolonomy, toK_apply, mul_assoc]

/-- The edge of the blocked lattice that crosses a B plaquette. -/
private def bPlaquette : TV ⊕ TV → FV
  | .inl v => tile (v, 1)
  | .inr v => tile (v, 3)

omit [Fintype G] [DecidableEq G] in
private theorem toK_action (i : TV ⊕ TV) (s : G) (x : FV → G) :
    Φ (quantumDoubleSpinAction (bPlaquette i) s x) =
      quantumDoubleKLatticeBondPermutation (torusEdgeEquiv i) s (Φ x) := by
  have hR (v : TV) : torusRightEdge v = torusEdgeEquiv (.inl v) := rfl
  have hU (v : TV) : torusUpEdge v = torusEdgeEquiv (.inr v) := rfl
  have key (j : TV ⊕ TV) : (Pi.mulSingle (torusEdgeEquiv i) s : ManyBody.Edge _ → G)
      (torusEdgeEquiv j) = if bPlaquette j = bPlaquette i then s else 1 := by
    have hinj : Function.Injective (bPlaquette (width := width) (height := height)) := by
      rintro (a | a) (b | b) h <;> simp [bPlaquette] at h <;> simp [h]
    simp only [Pi.mulSingle_apply, EmbeddingLike.apply_eq_iff_eq, hinj.eq_iff]
  have hl (v : TV) : bPlaquette (.inl v) = tile (v, 1) := rfl
  have hr (v : TV) : bPlaquette (.inr v) = tile (v, 3) := rfl
  funext v
  obtain ⟨t0, t1, t2, t3⟩ := quantumDoubleArrowTail_tile v
  obtain ⟨h0, h1, h2, h3⟩ := quantumDoubleArrowHead_tile v
  simp only [quantumDoubleKLatticeBondPermutation, quantumDoubleKLatticeGaugePermutation,
    MonoidHom.comp_apply, MonoidHom.mulSingle_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    Equiv.coe_fn_mk, quantumDoubleKLatticeGauge, torusDownEdge, torusLeftEdge, hR, hU, key,
    toK_apply, quantumDoubleSpinAction]
  simp only [hl, hr, t0, t1, t2, t3, h0, h1, h2, h3, _root_.mul_inv_rev, inv_inv, mul_assoc]

/-- A B plaquette becomes the term of the bond that crosses it. -/
theorem reindex_quantumDoubleSpinTerm_bPlaquette (i : TV ⊕ TV) :
    reindex Φ Φ (quantumDoubleSpinTerm (i.elim (fun v ↦ tile (v, 1)) fun v ↦ tile (v, 3))) =
      quantumDoubleKLatticeBondTerm (torusEdgeEquiv i) := by
  have hi : i.elim (fun v ↦ tile (v, 1)) (fun v ↦ tile (v, 3)) = bPlaquette i := by
    cases i <;> rfl
  have hc : ¬ (corner (bPlaquette i) = 0 ∨ corner (bPlaquette i) = 2) := by
    cases i <;> simp [bPlaquette, quantumDoublePeriodicCorner_tile]
  rw [hi, quantumDoubleSpinTerm, ite_eq_right hc, quantumDoubleKLatticeBondTerm,
    quantumDoubleKLatticeBondAverage]
  change reindexAlgEquiv ℂ ℂ Φ _ = _
  simp only [map_sub, map_one, map_smul, map_sum]
  congr 2
  exact Finset.sum_congr rfl fun s _ ↦ reindex_permMatrixHom Φ _ _ (toK_action i s)

/-- Every term of the Hamiltonian on the original spins is a term of the blocked lattice. -/
theorem exists_reindex_quantumDoubleSpinTerm (p : FV) :
    ∃ i, reindex Φ Φ (quantumDoubleSpinTerm p) =
      (quantumDoubleKInteraction G width height).term i := by
  obtain ⟨⟨v, j⟩, rfl⟩ :=
    (kitaevPeriodicTilingEquiv (width := width) (height := height)).surjective p
  match j with
  | 0 => exact ⟨.inr (.inl v), reindex_quantumDoubleSpinTerm_zero v⟩
  | 1 => exact ⟨.inr (.inr _), reindex_quantumDoubleSpinTerm_bPlaquette (.inl v)⟩
  | 2 => exact ⟨.inl v, reindex_quantumDoubleSpinTerm_two v⟩
  | 3 => exact ⟨.inr (.inr _), reindex_quantumDoubleSpinTerm_bPlaquette (.inr v)⟩

/-- **The Hamiltonian of the double model on the original spins is the Hamiltonian of the blocked
lattice**, after grouping and inverting the spins. -/
theorem reindex_quantumDoubleSpinHamiltonian :
    reindex Φ Φ (quantumDoubleSpinHamiltonian G width height) =
      quantumDoubleKHamiltonian G width height := by
  have hB := fun i ↦ reindex_quantumDoubleSpinTerm_bPlaquette (G := G) (width := width)
    (height := height) i
  change reindexAlgEquiv ℂ ℂ Φ _ = _
  rw [quantumDoubleSpinHamiltonian, map_sum, ← (tile).sum_comp, Fintype.sum_prod_type,
    quantumDoubleKHamiltonian_eq_sum, ← torusEdgeEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [Fin.sum_univ_four, Finset.sum_add_distrib, coe_reindexAlgEquiv,
    reindex_quantumDoubleSpinTerm_two, reindex_quantumDoubleSpinTerm_zero, ← hB, Sum.elim_inl,
    Sum.elim_inr]
  abel

/-- The terms of the Hamiltonian are orthogonal projections. -/
theorem isStarProjection_quantumDoubleSpinTerm (p : FV) :
    IsStarProjection (quantumDoubleSpinTerm (G := G) p) := by
  obtain ⟨i, hi⟩ := exists_reindex_quantumDoubleSpinTerm (G := G) p
  have h := quantumDoubleKInteraction_isStarProjection (G := G) i
  rw [← hi] at h
  refine ⟨(reindexAlgEquiv ℂ ℂ Φ).injective ?_, (reindex Φ Φ).injective ?_⟩
  · rw [map_mul]
    exact h.isIdempotentElem
  · exact h.isSelfAdjoint

/-- The terms of the Hamiltonian commute. -/
theorem commute_quantumDoubleSpinTerm (p q : FV) :
    Commute (quantumDoubleSpinTerm (G := G) p) (quantumDoubleSpinTerm q) := by
  obtain ⟨i, hi⟩ := exists_reindex_quantumDoubleSpinTerm (G := G) p
  obtain ⟨j, hj⟩ := exists_reindex_quantumDoubleSpinTerm (G := G) q
  have h := quantumDoubleKInteraction_commute (G := G) i j
  rw [← hi, ← hj] at h
  refine (reindexAlgEquiv ℂ ℂ Φ).injective ?_
  rw [map_mul, map_mul]
  exact h

/-! ### The ground space -/

private theorem ker_spin_eq_comap :
    (mulVecLin (quantumDoubleSpinHamiltonian G width height)).ker =
      (mulVecLin (quantumDoubleKHamiltonian G width height)).ker.comap
        (LinearEquiv.funCongrLeft ℂ ℂ (Φ).symm).toLinearMap := by
  ext ψ
  rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply,
    ← reindex_quantumDoubleSpinHamiltonian, reindex_apply, submatrix_mulVec_equiv]
  refine ((LinearEquiv.funCongrLeft ℂ ℂ (Φ).symm).map_eq_zero_iff
    (x := quantumDoubleSpinHamiltonian G width height *ᵥ ψ)).symm.trans ?_
  simp [LinearEquiv.funCongrLeft, LinearMap.funLeft, Function.comp_assoc]

/-- **The ground space of the double model on the original spins** is spanned by the closures of
the network of elementary tensors with commuting pairs of group elements. Source:
arXiv:1001.3807, lines 2883–2894. -/
theorem ker_quantumDoubleSpinHamiltonian :
    (mulVecLin (quantumDoubleSpinHamiltonian G width height)).ker =
      Submodule.span ℂ (Set.range fun p : {p : G × G // Commute p.1 p.2} ↦
        quantumDoublePeriodicElementaryClosure (width := width) (height := height)
          p.val.1 p.val.2) := by
  let e := LinearEquiv.funCongrLeft ℂ ℂ (Φ).symm
  have hM (ψ : (FV → G) → ℂ) : quantumDoubleGlobalToKMatrix *ᵥ ψ = e ψ :=
    funext fun y ↦ coordinateInclusion_equiv_mulVec Φ ψ y
  rw [ker_spin_eq_comap, ker_quantumDoubleKHamiltonian_eq_span_renormalizedElementary]
  simp only [hM]
  rw [Set.range_comp' e, ← LinearEquiv.coe_toLinearMap, Submodule.span_image,
    Submodule.comap_map_eq_of_injective e.injective]

/-- **The state of the network of elementary tensors is a ground state.** Source:
arXiv:1001.3807, lines 2883–2894. -/
theorem quantumDoubleSpinHamiltonian_mulVec_network :
    quantumDoubleSpinHamiltonian G width height *ᵥ
      quantumDoublePeriodicElementaryClosure (width := width) (height := height) 1 1 = 0 := by
  have h : quantumDoublePeriodicElementaryClosure (width := width) (height := height) (1 : G) 1 ∈
      (mulVecLin (quantumDoubleSpinHamiltonian G width height)).ker := by
    rw [ker_quantumDoubleSpinHamiltonian]
    exact Submodule.subset_span ⟨⟨(1, 1), Commute.one_right 1⟩, rfl⟩
  exact h

omit [Fact (2 < width)] [Fact (2 < height)] in
/-- The closures of the network with commuting group elements are nonzero. -/
theorem quantumDoublePeriodicElementaryClosure_ne_zero {g h : G} (hgh : Commute g h) :
    quantumDoublePeriodicElementaryClosure (width := width) (height := height) g h ≠ 0 :=
    fun h0 ↦ by
  have hK := quantumDoubleGlobalToKMatrix_mulVec_elementaryClosure (width := width)
    (height := height) g h
  rw [h0, mulVec_zero, torusGClosure_quantumDoubleKTensor_eq hgh] at hK
  refine smul_ne_zero ?_ (quantumDoubleKSectorVector_ne_zero _) hK.symm
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

/-- The degeneracy of the double model is the number of simultaneous conjugacy classes of commuting
pairs. -/
theorem finrank_ker_quantumDoubleSpinHamiltonian :
    Module.finrank ℂ (mulVecLin (quantumDoubleSpinHamiltonian G width height)).ker =
      Nat.card (CommutingPairConjugacyClass G) := by
  rw [ker_spin_eq_comap, ← finrank_ker_quantumDoubleKHamiltonian (width := width)
    (height := height)]
  exact ((LinearEquiv.funCongrLeft ℂ ℂ (Φ).symm).ofSubmodule' _).finrank_eq

end TNLean.PEPS
