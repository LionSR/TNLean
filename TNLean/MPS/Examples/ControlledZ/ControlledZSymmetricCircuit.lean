/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.ControlledZ.ControlledZCombinedSymmetry
public import QICLean.Circuit.Geometry.Ring
public import QICLean.Circuit.Model.Unitary
import QICLean.Analysis.Isometry.UnitPhaseScalar
import QICLean.ManyBody.Sites.Lattice.Ring
import QICLean.ManyBody.Sites.RegionUnion

/-!
# Locally symmetric bounded-range circuits on the ring

This module defines bounded-range ring geometries and locally symmetric unitary circuits built
on `QuantumCircuit.UnitaryCircuit` from `QICLean.Circuit.Model.Unitary`, and proves the
truncated-symmetry commutator factorization for circuits whose individual gates commute with
the combined `ℤ₂ × ℤ₂` symmetry `ControlledZGauging.combinedFamily` (`∏ Z` and `∏ CZ`).

Source context: Stephen (`arXiv:2404.15883`, Section 3.4) and Franco-Rubio
(`arXiv:2502.20257`, lines 3970–4001).

## Main definitions

* `ControlledZGauging.zmod2SqGenZ`, `ControlledZGauging.zmod2SqGenCZ`: the two generators
  `(1, 0)` and `(0, 1)` of `ℤ₂ × ℤ₂`.
* `ControlledZGauging.IsBoundedRangeGeometry`: ring geometries whose cells have positive cost
  and cycle-graph diameter at most `r` (covering `QuantumCircuit.Geometry.ring N` at `r = 1`
  as well as arbitrary `r`-local gates on `Fin N`).
* `ControlledZGauging.ringRangeGeometry`: the geometry of all subsets of `Fin N` of
  cycle-graph diameter at most `r`.
* `ControlledZGauging.IsLocallySymmetricLayer`, `ControlledZGauging.IsLocallySymmetricCircuit`:
  layers and unitary circuits whose individual local and onsite gates commute with every
  symmetry operator.
* `ControlledZGauging.truncZOp`, `ControlledZGauging.ringArc`: the truncated `∏_{k ∈ I} Z_k`
  string operator and contiguous arcs on `Fin N`.

## Main results

* `ControlledZGauging.isBoundedRangeGeometry_ring`,
  `ControlledZGauging.isBoundedRangeGeometry_ringRange`: range bounds for nearest-neighbour
  and `r`-local ring geometries.
* `ControlledZGauging.IsLocallySymmetricCircuit.commute_op`: the circuit operator of a locally
  symmetric unitary circuit commutes with every symmetry operator.
* `ControlledZGauging.exists_boundaryOperators_truncZ_mul_op`: for any locally
  `combinedFamily`-symmetric bounded-range unitary circuit `c` of depth at most `T`,
  `truncZOp N I * c.op = M_L * M_R * c.op * truncZOp N I` with disjointly supported unitary
  boundary operators commuting with `combinedFamily`.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators
open Matrix ManyBody MPOTensor QuantumCircuit SimpleGraph Fin.CommRing

namespace ControlledZGauging

/-- The first generator `(1, 0)` of `ℤ₂ × ℤ₂`, corresponding to `∏ Z`. -/
abbrev zmod2SqGenZ : Multiplicative (ZMod 2 × ZMod 2) :=
  Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)

/-- The second generator `(0, 1)` of `ℤ₂ × ℤ₂`, corresponding to `∏ CZ`. -/
abbrev zmod2SqGenCZ : Multiplicative (ZMod 2 × ZMod 2) :=
  Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)

lemma zmod2Sq_mul_comm (g h : Multiplicative (ZMod 2 × ZMod 2)) : g * h = h * g := by
  change Multiplicative.ofAdd (g.toAdd + h.toAdd) = Multiplicative.ofAdd (h.toAdd + g.toAdd)
  rw [add_comm]

/-! ### Bounded-range ring geometries and locally symmetric circuits -/

variable {N : ℕ}

/-- A geometry on the ring `Fin N` has bounded range `r` when every cell has positive cost and
cycle-graph diameter at most `r`. -/
structure IsBoundedRangeGeometry (Γ : Geometry (Fin N)) (r : ℕ) : Prop where
  /-- Every cell carries positive cost, so depth bounds the number of non-onsite layers. -/
  cost_pos : ∀ b : Γ.Cell, 0 < Γ.cost b
  /-- Every cell has cycle-graph diameter at most `r`. -/
  diam_le : ∀ b : Γ.Cell, ∀ x ∈ Γ.cell b, ∀ y ∈ Γ.cell b,
    (cycleGraph N).edist x y ≤ r

/-- The nearest-neighbour ring geometry `QuantumCircuit.Geometry.ring N` has range `1`. -/
theorem isBoundedRangeGeometry_ring [NeZero N] : IsBoundedRangeGeometry (Geometry.ring N) 1 where
  cost_pos := Geometry.ring_cost_pos
  diam_le b x hx y hy := by
    have hcell : (Geometry.ring N).cell b = {b, b + 1} := Geometry.ring_cell b
    rw [hcell, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hadj : (cycleGraph N).edist b (b + 1) ≤ 1 := by
      have hm : b + 1 ∈ graphNeighborhood (cycleGraph N) {b} 1 :=
        mem_graphNeighborhood_cycleGraph.mpr
          ⟨b, Finset.mem_singleton_self b, 1, by simp, by simp⟩
      obtain ⟨z, hz, hle⟩ := mem_graphNeighborhood.mp hm
      rwa [Finset.mem_singleton.mp hz] at hle
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · exact hadj
    · rwa [SimpleGraph.edist_comm]
    · simp

/-- The geometry on `Fin N` whose cells are all subsets of cycle-graph diameter at most `r`,
each of cost `1`. This includes all contiguous `k`-local gates with `k ≤ r + 1`. -/
def ringRangeGeometry (N r : ℕ) : Geometry (Fin N) where
  Cell := {B : Finset (Fin N) // ∀ x ∈ B, ∀ y ∈ B, (cycleGraph N).edist x y ≤ r}
  cell B := B.val
  cost _ := 1

instance instFintypeRingRangeCell (N r : ℕ) : Fintype (ringRangeGeometry N r).Cell :=
  Subtype.fintype _

/-- `ringRangeGeometry N r` satisfies `IsBoundedRangeGeometry` with range `r`. -/
theorem isBoundedRangeGeometry_ringRange (r : ℕ) :
    IsBoundedRangeGeometry (ringRangeGeometry N r) r where
  cost_pos _ := Nat.one_pos
  diam_le b := b.property

/-- One neighbourhood step of a range-`r` geometry lies inside the radius-`r` cycle ball. -/
theorem IsBoundedRangeGeometry.neighbourhood_subset {Γ : Geometry (Fin N)} [Fintype Γ.Cell]
    {r : ℕ} (hΓ : IsBoundedRangeGeometry Γ r) (R : Finset (Fin N)) :
    Γ.neighbourhood R ⊆ graphNeighborhood (cycleGraph N) R r := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact subset_graphNeighborhood hv
  · obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hb).2
    rw [Finset.mem_inter] at hw
    exact mem_graphNeighborhood.mpr ⟨w, hw.2, hΓ.diam_le b w hw.1 v hvb⟩

/-- `k` neighbourhood steps of a range-`r` geometry lie inside the radius-`(k * r)` cycle ball. -/
theorem IsBoundedRangeGeometry.iterate_neighbourhood_subset {Γ : Geometry (Fin N)}
    [Fintype Γ.Cell] {r : ℕ} (hΓ : IsBoundedRangeGeometry Γ r) (R : Finset (Fin N)) (k : ℕ) :
    Γ.neighbourhood^[k] R ⊆ graphNeighborhood (cycleGraph N) R (k * r) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_mul, graphNeighborhood_zero]
    exact subset_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    exact ((Γ.neighbourhood_mono ih).trans (hΓ.neighbourhood_subset _)).trans
      graphNeighborhood_graphNeighborhood_subset

/-- A layer is **locally symmetric** under a family of operators `ρ` when every gate on a cell
and every onsite gate commutes with `ρ g` for all `g`.
Source: `arXiv:2404.15883`, Section 3.4 ("finite-depth quantum circuit whose gates commute"). -/
def IsLocallySymmetricLayer {G : Type*} {Γ : Geometry (Fin N)} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (ρ : G → Matrix (Config X) (Config X) ℂ) (L : Layer Γ KrausGate X X) : Prop :=
  ∀ (β : L.Block) (j : L.BlockIndex β) (g : G),
    Commute (place (L.region β) (L.blockKraus KrausGate.ev β j)) (ρ g)

/-- A unitary circuit is **locally symmetric** under `ρ` when every layer is locally symmetric.
Source: `arXiv:2404.15883`, Section 3.4. -/
def IsLocallySymmetricCircuit {G : Type*} {Γ : Geometry (Fin N)} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (ρ : G → Matrix (Config X) (Config X) ℂ) (c : UnitaryCircuit Γ X) : Prop :=
  ∀ L ∈ c.layers, IsLocallySymmetricLayer ρ L

private theorem conjTranspose_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : Uᴴ ∈ unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

private theorem block_place_commute {Γ : Geometry (Fin N)} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (L : Layer Γ KrausGate X X) (i : L.Index) {β β' : L.Block} (hne : β ≠ β') :
    Commute (place (L.region β) (L.blockKraus KrausGate.ev β (L.indexEquiv i β)))
      (place (L.region β') (L.blockKraus KrausGate.ev β' (L.indexEquiv i β'))) :=
  commute_of_mem_supportedOperators_of_disjoint
    (place_mem_supportedOperators _) (place_mem_supportedOperators _) (L.region_disjoint hne)

private def layerBlockProd {Γ : Geometry (Fin N)} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (L : Layer Γ KrausGate X X) (i : L.Index) (s : Finset L.Block) :
    Matrix (Config X) (Config X) ℂ :=
  s.noncommProd (fun β ↦ place (L.region β) (L.blockKraus KrausGate.ev β (L.indexEquiv i β)))
    (fun _ _ _ _ hne ↦ block_place_commute L i hne)

private theorem layerBlockProd_empty {Γ : Geometry (Fin N)} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (L : Layer Γ KrausGate X X) (i : L.Index) :
    layerBlockProd L i ∅ = 1 :=
  Finset.noncommProd_empty _ _

private theorem layerBlockProd_insert {Γ : Geometry (Fin N)} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (L : Layer Γ KrausGate X X) [DecidableEq L.Block] (i : L.Index) {β : L.Block}
    {s : Finset L.Block} (hβ : β ∉ s) :
    layerBlockProd L i (insert β s) =
      place (L.region β) (L.blockKraus KrausGate.ev β (L.indexEquiv i β)) *
        layerBlockProd L i s :=
  Finset.noncommProd_insert_of_notMem s β _ _ hβ

private theorem layerBlockProd_apply {Γ : Geometry (Fin N)} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (L : Layer Γ KrausGate X X) (i : L.Index) (s : Finset L.Block) (y x : Config X) :
    layerBlockProd L i s y x =
      if ∀ v ∉ s.biUnion L.region, y v = x v then
        ∏ β ∈ s,
          L.blockKraus KrausGate.ev β (L.indexEquiv i β) (fun v ↦ y v) (fun v ↦ x v)
      else 0 := by
  classical
  induction s using Finset.induction_on generalizing y x with
  | empty =>
    rw [layerBlockProd_empty, Finset.biUnion_empty, Finset.prod_empty, Matrix.one_apply]
    exact ite_congr (by simp only [funext_iff, Finset.notMem_empty, not_false_eq_true,
      true_implies]) (fun _ ↦ rfl) fun _ ↦ rfl
  | insert β s hβ ih =>
    rw [layerBlockProd_insert L i hβ, Matrix.mul_apply]
    have hdisj : Disjoint (L.region β) (s.biUnion L.region) :=
      Finset.disjoint_right.mpr fun v hv hvβ ↦ by
        obtain ⟨β', hβ', hvβ'⟩ := Finset.mem_biUnion.mp hv
        exact Finset.disjoint_left.mp (L.region_disjoint fun h ↦ hβ (by subst h; exact hβ'))
          hvβ hvβ'
    split_ifs with hout
    · let z₀ : Config X := fun v ↦ if v ∈ L.region β then x v else y v
      rw [Finset.sum_eq_single z₀]
      · have hz1 : ∀ v ∉ L.region β, y v = z₀ v := fun v hv ↦ by simp [z₀, hv]
        have hz2 : ∀ v ∉ s.biUnion L.region, z₀ v = x v := fun v hv ↦ by
          by_cases hvb : v ∈ L.region β
          · simp [z₀, hvb]
          · simp only [z₀, hvb, ↓reduceIte]
            refine hout v ?_
            rw [Finset.biUnion_insert, Finset.mem_union, not_or]
            exact ⟨hvb, hv⟩
        rw [place_apply, ih, Finset.prod_insert hβ]
        split_ifs
        · congr 1
          · congr 1; funext v; simp [z₀, v.property]
          · refine Finset.prod_congr rfl fun β' hβ' ↦ ?_
            congr 1; funext v
            have hvnot : v.val ∉ L.region β :=
              Finset.disjoint_right.mp hdisj (Finset.mem_biUnion.mpr ⟨β', hβ', v.property⟩)
            simp [z₀, hvnot]
      · intro z _ hz
        rw [place_apply, ih]
        split_ifs with h1 h2
        · exfalso; apply hz; funext v
          by_cases hvb : v ∈ L.region β
          · simp only [z₀, hvb, ↓reduceIte]
            exact h2 v (Finset.disjoint_left.mp hdisj hvb)
          · simp only [z₀, hvb, ↓reduceIte]; exact (h1 v hvb).symm
        all_goals simp
      · intro h; exact absurd (Finset.mem_univ z₀) h
    · push Not at hout
      obtain ⟨v, hv, hne⟩ := hout
      rw [Finset.biUnion_insert, Finset.mem_union, not_or] at hv
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [place_apply, ih]
      split_ifs with h1 h2
      · exact absurd ((h1 v hv.1).trans (h2 v hv.2)) hne
      all_goals simp

private theorem layerBlockProd_univ {Γ : Geometry (Fin N)} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (L : Layer Γ KrausGate X X) (i : L.Index) :
    layerBlockProd L i Finset.univ = L.kraus KrausGate.ev i := by
  ext y x
  rw [layerBlockProd_apply, L.kraus_apply_eq_prod]
  have hall : ∀ v : Fin N, v ∈ (Finset.univ : Finset L.Block).biUnion L.region := fun v ↦
    Finset.mem_biUnion.mpr ⟨L.blockOf v, Finset.mem_univ _, L.mem_region_blockOf v⟩
  exact ite_eq_left fun v hv ↦ absurd (hall v) hv

private theorem layerBlockProd_mem_supportedOperators {Γ : Geometry (Fin N)} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (L : Layer Γ KrausGate X X) (i : L.Index) (s : Finset L.Block) :
    layerBlockProd L i s ∈ supportedOperators X (s.biUnion L.region) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [layerBlockProd_empty]; exact (supportedOperators X _).one_mem
  | insert β s hβ ih =>
    rw [layerBlockProd_insert L i hβ, Finset.biUnion_insert]
    exact (supportedOperators X _).mul_mem
      (supportedOperators_mono Finset.subset_union_left (place_mem_supportedOperators _))
      (supportedOperators_mono Finset.subset_union_right ih)

private theorem layerBlockProd_union {Γ : Geometry (Fin N)} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (L : Layer Γ KrausGate X X) [DecidableEq L.Block] (i : L.Index)
    {s₁ s₂ : Finset L.Block} (hd : Disjoint s₁ s₂) :
    layerBlockProd L i (s₁ ∪ s₂) = layerBlockProd L i s₁ * layerBlockProd L i s₂ :=
  Finset.noncommProd_union_of_disjoint hd _ _

private theorem layerBlockProd_commute {Γ : Geometry (Fin N)} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    {L : Layer Γ KrausGate X X} (i : L.Index) (s : Finset L.Block)
    {M : Matrix (Config X) (Config X) ℂ}
    (h : ∀ β ∈ s,
      Commute (place (L.region β) (L.blockKraus KrausGate.ev β (L.indexEquiv i β))) M) :
    Commute (layerBlockProd L i s) M := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [layerBlockProd_empty]; exact Commute.one_left M
  | insert β s hβ ih =>
    rw [layerBlockProd_insert L i hβ]
    exact (h β (Finset.mem_insert_self _ _)).mul_left
      (ih fun β' h' ↦ h β' (Finset.mem_insert_of_mem h'))

private theorem layerBlockProd_mem_unitaryGroup {Γ : Geometry (Fin N)} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Nonempty (X s)]
    {L : Layer Γ KrausGate X X} (hU : L.Forall KrausGate.ev KrausFamily.IsUnitary)
    (i : L.Index) (s : Finset L.Block) :
    layerBlockProd L i s ∈ unitaryGroup (Config X) ℂ := by
  classical
  have hblk (β : L.Block) :
      place (L.region β) (L.blockKraus KrausGate.ev β (L.indexEquiv i β)) ∈
        unitaryGroup (Config X) ℂ := by
    cases β with
    | inl b => exact place_mem_unitaryGroup_iff.mpr ((hU.1 b).2 (L.indexEquiv i (.inl b)))
    | inr s =>
      have hmul := Matrix.mem_unitaryGroup_iff'.mp ((hU.2 s).2 (L.indexEquiv i (.inr s)))
      refine place_mem_unitaryGroup_iff.mpr (Matrix.mem_unitaryGroup_iff'.mpr ?_)
      let u0 : {v : Fin N // v ∈ L.region (.inr s)} := ⟨s.val, Finset.mem_singleton_self s.val⟩
      ext a c
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
      have hsum : (∑ z : RegionConfig X (L.region (.inr s)),
          (L.blockKraus KrausGate.ev (.inr s) (L.indexEquiv i (.inr s)))ᴴ a z *
            L.blockKraus KrausGate.ev (.inr s) (L.indexEquiv i (.inr s)) z c) =
          ∑ x : X s.val, star ((L.onsite s).op (L.indexEquiv i (.inr s)) x (a u0)) *
            (L.onsite s).op (L.indexEquiv i (.inr s)) x (c u0) :=
        Fintype.sum_equiv (ManyBody.siteEquiv X s.val) _ _ fun _ ↦ rfl
      rw [hsum]
      have hkey := congrFun (congrFun hmul (a u0)) (c u0)
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] at hkey
      have hac : a = c ↔ a u0 = c u0 :=
        ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun v ↦ by
          rw [(Subtype.ext (Finset.mem_singleton.mp v.property) : v = u0), h]⟩
      refine hkey.trans ?_
      by_cases h : a = c
      · simp [h]
      · have hne : a u0 ≠ c u0 := fun hu ↦ h (hac.mpr hu)
        simp [h, hne]
  induction s using Finset.induction_on with
  | empty => rw [layerBlockProd_empty]; exact (unitaryGroup (Config X) ℂ).one_mem
  | insert β s hβ ih =>
    rw [layerBlockProd_insert L i hβ]
    exact (unitaryGroup (Config X) ℂ).mul_mem (hblk β) ih

/-- The operator of a locally symmetric unitary circuit commutes with every symmetry operator. -/
theorem IsLocallySymmetricCircuit.commute_op {G : Type*} {Γ : Geometry (Fin N)}
    {X : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    {ρ : G → Matrix (Config X) (Config X) ℂ} {c : UnitaryCircuit Γ X}
    (hc : IsLocallySymmetricCircuit ρ c) (g : G) :
    Commute c.op (ρ g) := by
  have hseq : ∀ (Ls : List (Layer Γ KrausGate X X))
      (hsym : ∀ L ∈ Ls, IsLocallySymmetricLayer ρ L)
      (p : (Circuit.seq Ls).Index),
      Commute ((Circuit.seq Ls).kraus KrausGate.ev p) (ρ g) := by
    intro Ls
    induction Ls with
    | nil => intro _ _; exact Commute.one_left (ρ g)
    | cons L Ls ih =>
      intro hsym ⟨i, j⟩
      have h1 : Commute (L.kraus KrausGate.ev i) (ρ g) := by
        rw [← layerBlockProd_univ]
        exact layerBlockProd_commute i Finset.univ fun β _ ↦
          hsym L List.mem_cons_self β (L.indexEquiv i β) g
      exact (ih (fun L' h ↦ hsym L' (List.mem_cons_of_mem L h)) j).mul_left h1
  rw [c.op_eq_smul_kraus default]
  exact (hseq c.layers hc (default : c.toCircuit.Index)).smul_left c.phase

/-- The truncated on-site `∏_{k ∈ I} Z_k` string operator on `Fin N` qubits. -/
def truncZOp (N : ℕ) (I : Finset (Fin N)) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.diagonal fun σ ↦ ∏ k ∈ I, zSign (σ k)

theorem truncZOp_mul_self (I : Finset (Fin N)) : truncZOp N I * truncZOp N I = 1 := by
  rw [truncZOp, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext σ; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  generalize σ k = a; fin_cases a <;> simp [zSign]

theorem truncZOp_conjTranspose (I : Finset (Fin N)) : (truncZOp N I)ᴴ = truncZOp N I := by
  rw [truncZOp, Matrix.diagonal_conjTranspose]
  congr 1; funext σ; rw [Pi.star_apply, star_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  generalize σ k = a; fin_cases a <;> simp [zSign]

theorem truncZOp_mem_supportedOperators (I : Finset (Fin N)) :
    truncZOp N I ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) I :=
  diagonal_mem_supportedOperators (X := fun _ : Fin N ↦ Fin 2) fun _ _ h ↦
    Finset.prod_congr rfl fun k hk ↦ by rw [h k hk]

theorem truncZOp_univ [NeZero N] :
    truncZOp N Finset.univ = mpo (combinedFamily.tensor zmod2SqGenZ) N := by
  rw [mpo_combinedFamily, truncZOp]
  congr 1; funext σ; exact Finset.prod_congr rfl fun k _ ↦ by simp [splitLegPhase, zmod2SqGenZ]

theorem truncZOp_commute_mpo_combinedFamily [NeZero N] (I : Finset (Fin N))
    (g : Multiplicative (ZMod 2 × ZMod 2)) :
    Commute (truncZOp N I) (mpo (combinedFamily.tensor g) N) := by
  rw [Commute, SemiconjBy, truncZOp, mpo_combinedFamily,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext σ; exact mul_comm _ _

lemma mpo_combinedFamily_conjTranspose [NeZero N] (g : Multiplicative (ZMod 2 × ZMod 2)) :
    (mpo (combinedFamily.tensor g) N)ᴴ = mpo (combinedFamily.tensor g) N := by
  rw [mpo_combinedFamily, Matrix.diagonal_conjTranspose]
  congr 1; funext σ; rw [Pi.star_apply, star_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hz : zSign (σ k) = 1 ∨ zSign (σ k) = -1 := by
    generalize σ k = a; fin_cases a <;> simp [zSign]
  have hc : czSign (σ k) (σ (k + 1)) = 1 ∨ czSign (σ k) (σ (k + 1)) = -1 := by
    generalize σ k = a; generalize σ (k + 1) = b; fin_cases a <;> fin_cases b <;> simp [czSign]
  simp only [splitLegPhase]
  split_ifs <;> rcases hz with hz | hz <;> rcases hc with hc | hc <;> simp [hz, hc]

lemma commute_conjTranspose_of_selfAdj {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hAB : Commute A B) (hB : Bᴴ = B) : Commute Aᴴ B := by
  have h := congrArg Matrix.conjTranspose hAB.eq
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB] at h
  exact h.symm

private theorem commute_truncZ_of_subset_or_disjoint [NeZero N] {I B : Finset (Fin N)}
    {A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hA : A ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) B)
    (hZ : Commute A (mpo (combinedFamily.tensor zmod2SqGenZ) N))
    (hBI : B ⊆ I ∨ Disjoint B I) :
    Commute A (truncZOp N I) := by
  rcases hBI with hsub | hdisj
  · have hfac : truncZOp N I = mpo (combinedFamily.tensor zmod2SqGenZ) N * truncZOp N Iᶜ := by
      have h : truncZOp N Finset.univ = truncZOp N I * truncZOp N Iᶜ := by
        rw [truncZOp, truncZOp, truncZOp, Matrix.diagonal_mul_diagonal]
        congr 1; funext σ; exact (Finset.prod_mul_prod_compl I _).symm
      rw [← truncZOp_univ, h, Matrix.mul_assoc, truncZOp_mul_self, Matrix.mul_one]
    rw [hfac]
    exact hZ.mul_right (commute_of_mem_supportedOperators_of_disjoint hA
      (truncZOp_mem_supportedOperators Iᶜ) (Disjoint.mono_left hsub disjoint_compl_right))
  · exact commute_of_mem_supportedOperators_of_disjoint hA
      (truncZOp_mem_supportedOperators I) hdisj

/-- The contiguous arc `{k : Fin N | L ≤ k.val ∧ k.val ≤ R}` on the ring `Fin N`. -/
def ringArc (N L R : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun k ↦ L ≤ k.val ∧ k.val ≤ R

private lemma fin_add_natCast_val [NeZero N] {x : Fin N} {m : ℕ} (hm : x.val + m < N) :
    (x + (Int.cast (m : ℤ) : Fin N)).val = x.val + m := by
  have hmN : m % N = m := Nat.mod_eq_of_lt (by omega)
  rw [Int.cast_natCast, Fin.val_add, Fin.val_natCast, hmN, Nat.mod_eq_of_lt hm]

private lemma fin_add_neg_natCast_val [NeZero N] {x : Fin N} {d : ℕ} (hd : d ≤ x.val) :
    (x + (Int.cast (-(d : ℤ)) : Fin N)).val = x.val - d := by
  have hx := x.isLt
  rw [Int.cast_neg, Int.cast_natCast]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd_val : ((d : Fin N)).val = d := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hd_ne : (d : Fin N) ≠ 0 := fun h ↦ hd0 (by simpa [hd_val] using congrArg Fin.val h)
    rw [Fin.val_add, Fin.val_neg, hd_val]
    simp only [hd_ne, ↓reduceIte]
    have hsum : x.val + (N - d) = N + (x.val - d) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem graphNeighborhood_singleton_subset_ringArc [NeZero N] {x W : ℕ}
    (h1 : W ≤ x) (h2 : x + W < N) :
    graphNeighborhood (cycleGraph N) {⟨x, by omega⟩} W ⊆ ringArc N (x - W) (x + W) := by
  intro k hk
  obtain ⟨y, hy, m, hm, rfl⟩ := mem_graphNeighborhood_cycleGraph.mp hk
  rw [Finset.mem_singleton.mp hy]
  have hm' := abs_le.mp hm
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_cases hm0 : 0 ≤ m
  · lift m to ℕ using hm0
    rw [fin_add_natCast_val (x := ⟨x, by omega⟩) (by simpa using by omega)]
    simp; omega
  · set d : ℕ := (-m).toNat
    have hmd : m = -(d : ℤ) := by omega
    rw [hmd, fin_add_neg_natCast_val (x := ⟨x, by omega⟩) (by simpa using by omega)]
    simp; omega

theorem ringArc_subset_graphNeighborhood_singleton [NeZero N] {x w L R : ℕ} (hx : x < N)
    (hL : x ≤ L + w) (hR : R ≤ x + w) :
    ringArc N L R ⊆ graphNeighborhood (cycleGraph N) {⟨x, hx⟩} w := by
  intro k hk
  have hk' := (Finset.mem_filter.mp hk).2
  rcases le_total x k.val with h | h
  · refine mem_graphNeighborhood_cycleGraph.mpr ⟨⟨x, hx⟩, Finset.mem_singleton_self _,
      ((k.val - x : ℕ) : ℤ), abs_le.mpr ⟨by omega, by omega⟩, Fin.ext ?_⟩
    rw [fin_add_natCast_val (x := ⟨x, hx⟩) (by simp; omega)]; simp; omega
  · refine mem_graphNeighborhood_cycleGraph.mpr ⟨⟨x, hx⟩, Finset.mem_singleton_self _,
      -((x - k.val : ℕ) : ℤ), abs_le.mpr ⟨by omega, by omega⟩, Fin.ext ?_⟩
    rw [fin_add_neg_natCast_val (x := ⟨x, hx⟩) (by simp)]; simp; omega

/-- A cell that straddles an end of the arc lies near that end: it has a point within `r` of the
end, and all its points are within `r` of that one. -/
private theorem straddling_cell_subset_endpoints [NeZero N] {L R r : ℕ} (hLR : L ≤ R)
    (hL : r ≤ L) (hR : R + r < N) {B : Finset (Fin N)}
    (hdiam : ∀ x ∈ B, ∀ y ∈ B, (cycleGraph N).edist x y ≤ r)
    (hinter : (B ∩ ringArc N L R).Nonempty) (hnsub : ¬ B ⊆ ringArc N L R) :
    B ⊆ graphNeighborhood (cycleGraph N) {⟨L, by omega⟩} (2 * r) ∨
      B ⊆ graphNeighborhood (cycleGraph N) {⟨R, by omega⟩} (2 * r) := by
  obtain ⟨x, hx⟩ := hinter
  obtain ⟨hxB, hxI⟩ := Finset.mem_inter.mp hx
  obtain ⟨y, hyB, hyI⟩ := Finset.not_subset.mp hnsub
  simp only [ringArc, Finset.mem_filter, Finset.mem_univ, true_and] at hxI hyI
  have hy := (Finset.mem_filter.mp (graphNeighborhood_singleton_subset_ringArc (x := x.val)
    (by omega) (by omega)
    (mem_graphNeighborhood.mpr ⟨x, Finset.mem_singleton_self x, hdiam x hxB y hyB⟩))).2
  have hend {e : ℕ} (he : e < N) (h : e ≤ x.val + r ∧ x.val ≤ e + r) :
      B ⊆ graphNeighborhood (cycleGraph N) {⟨e, he⟩} (2 * r) := fun z hz ↦ by
    rw [two_mul]
    exact graphNeighborhood_graphNeighborhood_subset (mem_graphNeighborhood.mpr
      ⟨x, ringArc_subset_graphNeighborhood_singleton he h.1 h.2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl, le_rfl⟩), hdiam x hxB z hz⟩)
  rcases Nat.lt_or_ge y.val L with h | h
  · exact .inl (hend _ (by omega))
  · exact .inr (hend _ (by omega))

/-- Conjugation by a circuit of depth at most `T` enlarges the radius of a ball by `T * r`. -/
theorem IsBoundedRangeGeometry.mul_mul_conjTranspose_mem_supportedOperators [NeZero N]
    {Γ : Geometry (Fin N)} [Finite Γ.Cell] {r T m n : ℕ} (hΓ : IsBoundedRangeGeometry Γ r)
    (c : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2)) (hcT : c.depth ≤ T) (hmn : m + T * r ≤ n)
    {x : Fin N} {A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hA : A ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (graphNeighborhood (cycleGraph N) {x} m)) :
    c.op * A * c.opᴴ ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (graphNeighborhood (cycleGraph N) {x} n) := by
  let _ : Fintype Γ.Cell := Fintype.ofFinite Γ.Cell
  have h := c.adjoint.conjTranspose_mul_mul_mem_supportedOperators hΓ.cost_pos
    (c.depth_adjoint.trans_le hcT) hA
  rw [c.op_adjoint, Matrix.conjTranspose_conjTranspose] at h
  exact supportedOperators_mono (((hΓ.iterate_neighbourhood_subset _ T).trans
    graphNeighborhood_graphNeighborhood_subset).trans
      (graphNeighborhood_mono (cycleGraph N) {x} hmn)) h

private theorem truncZ_conj_mem_supportedOperators (I D : Finset (Fin N))
    {A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hA : A ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) D) :
    truncZOp N I * A * truncZOp N I ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) D := by
  have hd_is : Disjoint (I ∩ D) (I \ D) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hsplit : truncZOp N I = truncZOp N (I ∩ D) * truncZOp N (I \ D) := by
    rw [truncZOp, truncZOp, truncZOp, Matrix.diagonal_mul_diagonal]
    congr 1; funext σ
    have hiu : I ∩ D ∪ I \ D = I := by ext x; simp
    rw [← Finset.prod_union hd_is, hiu]
  have hcomm : Commute A (truncZOp N (I \ D)) :=
    commute_of_mem_supportedOperators_of_disjoint hA (truncZOp_mem_supportedOperators _)
      Finset.disjoint_sdiff
  have heq : truncZOp N I * A * truncZOp N I = truncZOp N (I ∩ D) * A * truncZOp N (I ∩ D) := by
    have hd : Commute (truncZOp N (I ∩ D)) (truncZOp N (I \ D)) :=
      commute_of_mem_supportedOperators_of_disjoint
        (truncZOp_mem_supportedOperators _) (truncZOp_mem_supportedOperators _) hd_is
    have hA' : truncZOp N (I \ D) * A * truncZOp N (I \ D) = A := by
      rw [← hcomm.eq, Matrix.mul_assoc, truncZOp_mul_self, Matrix.mul_one]
    calc truncZOp N I * A * truncZOp N I
        = truncZOp N (I ∩ D) * (truncZOp N (I \ D) * A * truncZOp N (I \ D)) *
            truncZOp N (I ∩ D) := by
          nth_rw 2 [hsplit]
          rw [hd.eq, hsplit]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA']
  rw [heq]
  have hID : truncZOp N (I ∩ D) ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) D :=
    supportedOperators_mono Finset.inter_subset_right (truncZOp_mem_supportedOperators _)
  exact (supportedOperators _ D).mul_mem ((supportedOperators _ D).mul_mem hID hA) hID

/-- The unitaries supported on `D` that commute with the combined symmetry operators. -/
private def symmetricOps [NeZero N] (D : Finset (Fin N)) :
    Submonoid (Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) where
  carrier := {K | K ∈ unitaryGroup (Fin N → Fin 2) ℂ ∧
    K ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) D ∧
      ∀ g, Commute K (mpo (combinedFamily.tensor g) N)}
  one_mem' := ⟨one_mem _, one_mem _, fun _ ↦ Commute.one_left _⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, mul_mem h.2.1 h'.2.1, fun g ↦ (h.2.2 g).mul_left (h'.2.2 g)⟩

private theorem symmetricOps_mono [NeZero N] {D D' : Finset (Fin N)} (h : D ⊆ D') :
    symmetricOps D ≤ symmetricOps D' :=
  fun _ hK ↦ ⟨hK.1, supportedOperators_mono h hK.2.1, hK.2.2⟩

private theorem commute_of_mem_symmetricOps [NeZero N] {D D' : Finset (Fin N)} (h : Disjoint D D')
    {A B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hA : A ∈ symmetricOps D)
    (hB : B ∈ symmetricOps D') : Commute A B :=
  commute_of_mem_supportedOperators_of_disjoint hA.2.1 hB.2.1 h

private theorem conjTranspose_mem_symmetricOps [NeZero N] {D : Finset (Fin N)}
    {A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hA : A ∈ symmetricOps D) :
    Aᴴ ∈ symmetricOps D :=
  ⟨conjTranspose_mem_unitaryGroup hA.1, star_mem hA.2.1, fun g ↦
    commute_conjTranspose_of_selfAdj (hA.2.2 g) (mpo_combinedFamily_conjTranspose g)⟩

/-- The group commutator of the string with a symmetric unitary stays in the same region. -/
private theorem truncZ_commutator_mem_symmetricOps [NeZero N] (I : Finset (Fin N))
    {D : Finset (Fin N)} {A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hA : A ∈ symmetricOps D) :
    truncZOp N I * A * truncZOp N I * Aᴴ ∈ symmetricOps D := by
  have hZ : truncZOp N I ∈ unitaryGroup (Fin N → Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, truncZOp_conjTranspose]
    exact truncZOp_mul_self I
  exact mul_mem ⟨mul_mem (mul_mem hZ hA.1) hZ, truncZ_conj_mem_supportedOperators I D hA.2.1,
    fun g ↦ ((truncZOp_commute_mpo_combinedFamily I g).mul_left (hA.2.2 g)).mul_left
      (truncZOp_commute_mpo_combinedFamily I g)⟩ (conjTranspose_mem_symmetricOps hA)

/-- Moving the string through one layer produces one symmetric unitary near each end: only the gates
that straddle an end fail to commute with the string. -/
private theorem layer_truncZ_commutator_factor [NeZero N] {Γ : Geometry (Fin N)}
    {r L R : ℕ} (hΓ : IsBoundedRangeGeometry Γ r) (hLR : L ≤ R)
    (hL : r ≤ L) (hR : R + r < N)
    (hsep : Disjoint (graphNeighborhood (cycleGraph N) {⟨L, by omega⟩} (2 * r))
      (graphNeighborhood (cycleGraph N) {⟨R, by omega⟩} (2 * r)))
    (lay : Layer Γ KrausGate (fun _ : Fin N ↦ Fin 2) (fun _ ↦ Fin 2))
    (hU : lay.Forall KrausGate.ev KrausFamily.IsUnitary)
    (hsym : IsLocallySymmetricLayer (fun g ↦ mpo (combinedFamily.tensor g) N) lay)
    (i : lay.Index) :
    ∃ K_L ∈ symmetricOps (graphNeighborhood (cycleGraph N) {⟨L, by omega⟩} (2 * r)),
      ∃ K_R ∈ symmetricOps (graphNeighborhood (cycleGraph N) {⟨R, by omega⟩} (2 * r)),
        truncZOp N (ringArc N L R) * lay.kraus KrausGate.ev i =
          K_L * K_R * lay.kraus KrausGate.ev i * truncZOp N (ringArc N L R) := by
  classical
  set I := ringArc N L R
  set D_L := graphNeighborhood (cycleGraph N) {⟨L, by omega⟩} (2 * r)
  set D_R := graphNeighborhood (cycleGraph N) {⟨R, by omega⟩} (2 * r)
  let s_L : Finset lay.Block := Finset.univ.filter fun β ↦
    (lay.region β ∩ I).Nonempty ∧ ¬ lay.region β ⊆ I ∧ lay.region β ⊆ D_L
  let s_R : Finset lay.Block := Finset.univ.filter fun β ↦
    (lay.region β ∩ I).Nonempty ∧ ¬ lay.region β ⊆ I ∧ ¬ lay.region β ⊆ D_L
  let s_C : Finset lay.Block := Finset.univ.filter fun β ↦
    lay.region β ⊆ I ∨ Disjoint (lay.region β) I
  have hpart : Finset.univ = s_L ∪ (s_R ∪ s_C) := by
    ext β
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, s_C, s_L,
      s_R]
    by_cases h1 : (lay.region β ∩ I).Nonempty
    · by_cases h2 : lay.region β ⊆ I
      · exact Or.inr (Or.inr (Or.inl h2))
      · by_cases h3 : lay.region β ⊆ D_L
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at h1
      exact Or.inr (Or.inr (Or.inr h1))
  have hdC : ∀ β ∈ s_C, β ∉ s_L ∧ β ∉ s_R := fun β hC ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s_C, s_L, s_R,
      Finset.disjoint_iff_inter_eq_empty] at hC ⊢
    rcases hC with h | h <;> simp [h]
  have hd_L : Disjoint s_L (s_R ∪ s_C) := Finset.disjoint_left.mpr fun β h1 h2 ↦
    (Finset.mem_union.mp h2).elim
      (fun h2 ↦ (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2.2)
      fun h2 ↦ (hdC β h2).1 h1
  have hd_R : Disjoint s_R s_C := Finset.disjoint_right.mpr fun β h ↦ (hdC β h).2
  have hsR_sub : s_R.biUnion lay.region ⊆ D_R := by
    intro v hv
    obtain ⟨β, hβ, hvβ⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨_, hinter, hnsub, hnL⟩ := Finset.mem_filter.mp hβ
    have hdiam : ∀ x ∈ lay.region β, ∀ y ∈ lay.region β,
        (cycleGraph N).edist x y ≤ r := by
      cases β with
      | inl b => exact hΓ.diam_le b.val
      | inr s =>
        intro x hx y hy
        rw [Layer.region, Finset.mem_singleton] at hx hy; subst hx; subst hy; simp
    rcases straddling_cell_subset_endpoints hLR hL hR hdiam hinter hnsub with hLsub | hRsub
    · exact absurd hLsub hnL
    · exact hRsub hvβ
  have hsL_sub : s_L.biUnion lay.region ⊆ D_L := fun v hv ↦ by
    obtain ⟨β, hβ, hvβ⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp hβ).2.2.2 hvβ
  set U_L := layerBlockProd lay i s_L
  set U_R := layerBlockProd lay i s_R
  set U_C := layerBlockProd lay i s_C
  have hmem (s : Finset lay.Block) {D : Finset (Fin N)} (hs : s.biUnion lay.region ⊆ D) :
      layerBlockProd lay i s ∈ symmetricOps D :=
    ⟨layerBlockProd_mem_unitaryGroup hU i s,
      supportedOperators_mono hs (layerBlockProd_mem_supportedOperators lay i s),
      fun g ↦ layerBlockProd_commute i s fun β _ ↦ hsym β (lay.indexEquiv i β) g⟩
  have hUL : U_L ∈ symmetricOps D_L := hmem s_L hsL_sub
  have hUR : U_R ∈ symmetricOps D_R := hmem s_R hsR_sub
  have hUC : Commute U_C (truncZOp N I) :=
    layerBlockProd_commute i s_C fun β hβ ↦
      commute_truncZ_of_subset_or_disjoint (place_mem_supportedOperators _)
        (hsym β (lay.indexEquiv i β) zmod2SqGenZ) (Finset.mem_filter.mp hβ).2
  have hKR := truncZ_commutator_mem_symmetricOps I hUR
  refine ⟨_, truncZ_commutator_mem_symmetricOps I hUL, _, hKR, ?_⟩
  rw [← layerBlockProd_univ, hpart, layerBlockProd_union _ _ hd_L, layerBlockProd_union _ _ hd_R]
  change truncZOp N I * (U_L * (U_R * U_C)) = _ * (U_L * (U_R * U_C)) * _
  have hL1 : U_Lᴴ * U_L = 1 := Matrix.mem_unitaryGroup_iff'.mp hUL.1
  have hR1 : U_Rᴴ * U_R = 1 := Matrix.mem_unitaryGroup_iff'.mp hUR.1
  have hZ1 : truncZOp N I * truncZOp N I = 1 := truncZOp_mul_self I
  have hLK := commute_of_mem_symmetricOps hsep hUL hKR
  generalize truncZOp N I = Z at *
  calc Z * (U_L * (U_R * U_C))
      = Z * U_L * (Z * Z) * U_R * U_C * (Z * Z) := by
        rw [hZ1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Z * U_L * Z * (Z * U_R) * (U_C * Z) * Z := by simp only [Matrix.mul_assoc]
    _ = Z * U_L * Z * (U_Lᴴ * U_L) * (Z * U_R * Z * (U_Rᴴ * U_R)) * U_C * Z := by
        rw [hUC.eq, hL1, hR1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Z * U_L * Z * U_Lᴴ * (U_L * (Z * U_R * Z * U_Rᴴ)) * U_R * U_C * Z := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hLK.eq]; simp only [Matrix.mul_assoc]

/-- **Circuit commutator factorization for locally symmetric bounded-range circuits.**
For any locally `combinedFamily`-symmetric unitary circuit `c` of depth at most `T` on a
range-`r` ring geometry, conjugating the truncated string `truncZOp N (ringArc N L R)` produces
disjointly supported unitary boundary operators `M_L, M_R` commuting with `combinedFamily` such
that `truncZOp N I * c.op = M_L * M_R * c.op * truncZOp N I`.
Source: `arXiv:2404.15883`, Section 3.4. -/
theorem exists_boundaryOperators_truncZ_mul_op [NeZero N] {Γ : Geometry (Fin N)} [Finite Γ.Cell]
    {r T L R : ℕ} (hΓ : IsBoundedRangeGeometry Γ r) (hLR : L ≤ R)
    (hL : r ≤ L) (hR : R + r < N)
    (hsep : Disjoint (graphNeighborhood (cycleGraph N) {⟨L, by omega⟩} ((2 * T + 2) * r))
      (graphNeighborhood (cycleGraph N) {⟨R, by omega⟩} ((2 * T + 2) * r)))
    (c : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2)) (hcT : c.depth ≤ T)
    (hsym : IsLocallySymmetricCircuit (fun g ↦ mpo (combinedFamily.tensor g) N) c) :
    ∃ M_L M_R : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ,
      M_L ∈ unitaryGroup (Fin N → Fin 2) ℂ ∧
      M_R ∈ unitaryGroup (Fin N → Fin 2) ℂ ∧
      M_L ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
        (graphNeighborhood (cycleGraph N) {⟨L, by omega⟩} ((2 * T + 2) * r)) ∧
      M_R ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
        (graphNeighborhood (cycleGraph N) {⟨R, by omega⟩} ((2 * T + 2) * r)) ∧
      (∀ g, Commute M_L (mpo (combinedFamily.tensor g) N)) ∧
      (∀ g, Commute M_R (mpo (combinedFamily.tensor g) N)) ∧
      truncZOp N (ringArc N L R) * c.op = M_L * M_R * c.op * truncZOp N (ringArc N L R) := by
  let _ : Fintype Γ.Cell := Fintype.ofFinite Γ.Cell
  set I := ringArc N L R
  -- The boundary operators of the later layers multiply those of the first layer, conjugated by
  -- the later layers.
  have key (Ls : List (Layer Γ KrausGate (fun _ : Fin N ↦ Fin 2) (fun _ ↦ Fin 2)))
      (hLs : ∀ lay ∈ Ls, lay.Forall KrausGate.ev KrausFamily.IsUnitary)
      (hsymL : ∀ lay ∈ Ls, IsLocallySymmetricLayer (fun g ↦ mpo (combinedFamily.tensor g) N) lay)
      (hd : (Ls.map Layer.depth).sum ≤ T) :
      ∃ K_L ∈ symmetricOps (graphNeighborhood (cycleGraph N) {⟨L, by omega⟩} ((2 * T + 2) * r)),
      ∃ K_R ∈ symmetricOps (graphNeighborhood (cycleGraph N) {⟨R, by omega⟩} ((2 * T + 2) * r)),
        truncZOp N I * (⟨Ls, hLs, 1, by simp⟩ : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2)).op =
          K_L * K_R * (⟨Ls, hLs, 1, by simp⟩ : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2)).op *
            truncZOp N I := by
    induction Ls with
    | nil =>
      refine ⟨1, one_mem _, 1, one_mem _, ?_⟩
      change truncZOp N I * (UnitaryCircuit.id Γ (fun _ : Fin N ↦ Fin 2)).op =
        1 * 1 * (UnitaryCircuit.id Γ (fun _ : Fin N ↦ Fin 2)).op * truncZOp N I
      simp
    | cons lay Ls ih =>
      have hlay_u := hLs lay List.mem_cons_self
      have hLs_u : ∀ l ∈ Ls, l.Forall KrausGate.ev KrausFamily.IsUnitary :=
        fun l hl ↦ hLs l (List.mem_cons_of_mem lay hl)
      have hsymT := fun l hl ↦ hsymL l (List.mem_cons_of_mem lay hl)
      rw [List.map_cons, List.sum_cons] at hd
      obtain ⟨M_L, hML, M_R, hMR, hM⟩ := ih hLs_u hsymT (by omega)
      set c1 : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2) := UnitaryCircuit.ofLayer lay hlay_u
      set c2 : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2) := ⟨Ls, hLs_u, 1, by simp⟩
      obtain ⟨i₀⟩ :=
        (Layer.nonempty_unique_index_of_forall_isUnitary hlay_u).map fun u ↦ u.default
      have hrad : 2 * r ≤ (2 * T + 2) * r := Nat.mul_le_mul_right r (by omega)
      obtain ⟨K_L, hKL, K_R, hKR, hK⟩ :=
        layer_truncZ_commutator_factor hΓ hLR hL hR
          (hsep.mono (graphNeighborhood_mono _ _ hrad) (graphNeighborhood_mono _ _ hrad))
          lay hlay_u (hsymL lay List.mem_cons_self) i₀
      rw [← UnitaryCircuit.op_ofLayer lay hlay_u i₀] at hK
      change truncZOp N I * c1.op = K_L * K_R * c1.op * truncZOp N I at hK
      have hconj {x : Fin N} {K : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
          (hK : K ∈ symmetricOps (graphNeighborhood (cycleGraph N) {x} (2 * r))) :
          c2.op * K * c2.opᴴ ∈
            symmetricOps (graphNeighborhood (cycleGraph N) {x} ((2 * T + 2) * r)) := by
        refine ⟨mul_mem (mul_mem c2.op_mem_unitaryGroup hK.1)
          (conjTranspose_mem_unitaryGroup c2.op_mem_unitaryGroup), ?_, fun g ↦ ?_⟩
        · have hdep : c2.depth ≤ T := by
            rw [c2.depth_eq_sum]; exact (Nat.le_add_left _ _).trans hd
          exact hΓ.mul_mul_conjTranspose_mem_supportedOperators c2 hdep
            (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right r (by omega)) hK.2.1
        · have hc : IsLocallySymmetricCircuit (fun g ↦ mpo (combinedFamily.tensor g) N) c2 := hsymT
          exact ((hc.commute_op g).mul_left (hK.2.2 g)).mul_left
            (commute_conjTranspose_of_selfAdj (hc.commute_op g)
              (mpo_combinedFamily_conjTranspose g))
      refine ⟨_, mul_mem hML (hconj hKL), _, mul_mem hMR (hconj hKR), ?_⟩
      have hop : (⟨lay :: Ls, hLs, 1, by simp⟩ : UnitaryCircuit Γ _).op = c2.op * c1.op := by
        simpa [c1, c2, UnitaryCircuit.comp, UnitaryCircuit.ofLayer] using
          UnitaryCircuit.op_comp c1 c2
      have hcomm := commute_of_mem_symmetricOps hsep.symm hMR (hconj hKL)
      have h2 : c2.opᴴ * c2.op = 1 := c2.conjTranspose_op_mul_op
      rw [hop]
      calc truncZOp N I * (c2.op * c1.op)
          = M_L * M_R * c2.op * (truncZOp N I * c1.op) := by
            rw [← Matrix.mul_assoc, hM]; simp only [Matrix.mul_assoc]
        _ = M_L * M_R * c2.op * K_L * (c2.opᴴ * c2.op) * K_R * (c2.opᴴ * c2.op) * c1.op *
              truncZOp N I := by
            rw [hK, h2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = M_L * (M_R * (c2.op * K_L * c2.opᴴ)) * (c2.op * K_R * c2.opᴴ) * (c2.op * c1.op) *
              truncZOp N I := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hcomm.eq]; simp only [Matrix.mul_assoc]
  obtain ⟨M_L, hML, M_R, hMR, hM⟩ :=
    key c.layers c.isUnitary hsym (by rwa [← c.depth_eq_sum])
  refine ⟨M_L, M_R, hML.1, hMR.1, hML.2.1, hMR.2.1, hML.2.2, hMR.2.2, ?_⟩
  have hop : c.op = c.phase • (⟨c.layers, c.isUnitary, 1, by simp⟩ : UnitaryCircuit Γ _).op := by
    simp only [UnitaryCircuit.op, one_smul]; rfl
  rw [hop, Matrix.mul_smul, hM, Matrix.mul_smul, Matrix.smul_mul]

end ControlledZGauging
