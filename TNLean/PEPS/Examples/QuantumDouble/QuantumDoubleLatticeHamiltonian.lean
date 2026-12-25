/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleLatticeGauge
public import TNLean.PEPS.Graph.Plaquette.TwoPlaquetteGeometry
public import QICLean.ManyBody.Sites.Placement.Basic
public import QICLean.ManyBody.Dynamics.Interaction
import QICLean.ManyBody.Hamiltonian.FrustrationFree
import QICLean.Algebra.Matrix.MonomialMatrix
import QICLean.Representation.Character.TensorProduct
import QICLean.Representation.Twirl.FiniteGroupUnitaryAverage

/-!
# Full-lattice quantum-double Hamiltonian on the periodic torus

SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2861–2923: on the periodic `w × h`
torus (`3 ≤ w, h`), the blocked quantum-double Hamiltonian consists of three
families of orthogonal-projector penalty terms acting on the full ambient
four-spin physical space `(G⁴)^V`:

1. single-site diagonal product-one terms `h_local(v) = I - P_local(v)` supported
   on `{v}`;
2. four-site diagonal hole-plaquette terms `h_plaq(v) = I - P_plaq(v)` supported
   on `torusPlaquetteRegion v`;
3. two-site coherent bond-average terms `h_bond(e) = I - A_bond(e)` supported on
   the two endpoints `{e.1.1, e.1.2}` of every native edge `e` (horizontal and
   vertical, including seams), with normalization `|G|⁻¹`.

All placed terms are positive semidefinite orthogonal projectors, every pair of
terms commutes on the full ambient Hilbert space without any flatness
assumption, and the kernel of the total Hamiltonian is precisely the space of
functions supported on flat configurations that are invariant under the full
bond-gauge group `E → G`.

**Local fix (normalization):** The factor `|G|⁻¹` in the coherent bond average
is required for projector normalization.
**Scope restriction (native simple torus):** Both periods are at least three.
See `docs/paper-gaps/scp10_quantum_double_local_hamiltonian.tex` and
`docs/paper-gaps/rmp_peps_examples_small_torus.tex`.
-/

@[expose] public section

open ManyBody (Edge)
open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local notation "TV" => TorusVertex width height
local notation "E" => Edge (torusGraph width height)

section Terms

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Fact (2 < width)] [Fact (2 < height)] [Group G] in
private theorem isStarProjection_diagonal_ite
    (p : QuantumDoubleKLatticeConfig width height G → Prop) [DecidablePred p] :
    IsStarProjection (Matrix.diagonal fun x => if p x then (1 : ℂ) else 0) := by
  apply (isStarProjection_iff').mpr
  constructor
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  · change (Matrix.diagonal fun x => if p x then (1 : ℂ) else 0)ᴴ = _
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all

/-! ### Family 1: single-site local product-one terms -/

/-- The single-site product-one diagonal projector placed at vertex `v` on the
full ambient torus space. SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2918–2920. -/
def quantumDoubleKLatticeLocalProjector (v : TV) :
    Matrix (QuantumDoubleKLatticeConfig width height G)
      (QuantumDoubleKLatticeConfig width height G) ℂ :=
  Matrix.diagonal fun x => if quantumDoubleKHolonomy (x v) = 1 then 1 else 0

/-- The single-site local Hamiltonian term `I - P_v` at vertex `v`.
SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2918–2920. -/
def quantumDoubleKLatticeLocalTerm (v : TV) :
    Matrix (QuantumDoubleKLatticeConfig width height G)
      (QuantumDoubleKLatticeConfig width height G) ℂ :=
  1 - quantumDoubleKLatticeLocalProjector v

omit [Fact (2 < width)] [Fact (2 < height)] in
theorem quantumDoubleKLatticeLocalProjector_isStarProjection (v : TV) :
    IsStarProjection (quantumDoubleKLatticeLocalProjector (G := G) v) :=
  isStarProjection_diagonal_ite _

omit [Fact (2 < width)] [Fact (2 < height)] in
theorem quantumDoubleKLatticeLocalTerm_isStarProjection (v : TV) :
    IsStarProjection (quantumDoubleKLatticeLocalTerm (G := G) v) :=
  (quantumDoubleKLatticeLocalProjector_isStarProjection v).one_sub

omit [Fact (2 < width)] [Fact (2 < height)] [Fintype G] in
theorem quantumDoubleKLatticeLocalTerm_posSemidef (v : TV) :
    (quantumDoubleKLatticeLocalTerm (G := G) v).PosSemidef := by
  have h : quantumDoubleKLatticeLocalTerm (width := width) (height := height) (G := G) v =
      Matrix.diagonal fun x => if quantumDoubleKHolonomy (x v) = 1 then 0 else 1 := by
    ext x y
    simp only [quantumDoubleKLatticeLocalTerm, quantumDoubleKLatticeLocalProjector,
      Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [h, Matrix.posSemidef_diagonal_iff]
  intro x
  split_ifs <;> simp

/-- Coordinate identification of the single-site region `{v}` with `G⁴`. -/
def quantumDoubleKLocalSiteEquiv (v : TV) :
    ManyBody.RegionConfig (fun _ : TV => G × G × G × G) {v} ≃ G × G × G × G where
  toFun σ := σ ⟨v, Finset.mem_singleton_self v⟩
  invFun s _ := s
  left_inv σ := by
    funext ⟨w, hw⟩
    obtain rfl : w = v := Finset.mem_singleton.mp hw
    rfl
  right_inv _ := rfl

omit [Fact (2 < width)] [Fact (2 < height)] [Fintype G] in
/-- The full-lattice single-site term is literally the placement of
`quantumDoubleKLocalTerm` on `{v}`. -/
theorem quantumDoubleKLatticeLocalTerm_eq_place (v : TV) :
    quantumDoubleKLatticeLocalTerm (G := G) v =
      ManyBody.place (X := fun _ : TV => G × G × G × G) {v}
        (Matrix.reindex (quantumDoubleKLocalSiteEquiv v).symm
          (quantumDoubleKLocalSiteEquiv v).symm (quantumDoubleKLocalTerm (G := G))) := by
  ext σ τ
  rw [ManyBody.place_apply]
  change (1 - quantumDoubleKLatticeLocalProjector v) σ τ = _
  simp only [Matrix.sub_apply, Matrix.one_apply, quantumDoubleKLatticeLocalProjector,
    Matrix.diagonal_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    quantumDoubleKLocalSiteEquiv, Equiv.coe_fn_mk, quantumDoubleKLocalTerm,
    quantumDoubleKLocalProjector]
  by_cases hcompl : ∀ w ∉ ({v} : Finset TV), σ w = τ w
  · rw [ite_eq_left hcompl]
    have heq : σ = τ ↔ σ v = τ v := by
      refine ⟨fun h => congrFun h v, fun h => funext fun w => ?_⟩
      by_cases hw : w = v
      · subst hw; exact h
      · exact hcompl w (by simp [hw])
    simp only [heq]
  · rw [ite_eq_right hcompl]
    have hne : σ ≠ τ := by
      intro h
      apply hcompl
      intro w _
      exact congrFun h w
    simp [hne]

omit [Fact (2 < width)] [Fact (2 < height)] in
theorem quantumDoubleKLatticeLocalTerm_mem_supportedOperators (v : TV) :
    quantumDoubleKLatticeLocalTerm (G := G) v ∈
      ManyBody.supportedOperators (fun _ : TV => G × G × G × G) {v} := by
  rw [quantumDoubleKLatticeLocalTerm_eq_place]
  exact ManyBody.place_mem_supportedOperators _

/-! ### Family 2: four-site hole-plaquette terms -/

/-- The four-site hole-plaquette diagonal projector with lower-left block `v`.
SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2918–2921. -/
def quantumDoubleKLatticePlaquetteProjector (v : TV) :
    Matrix (QuantumDoubleKLatticeConfig width height G)
      (QuantumDoubleKLatticeConfig width height G) ℂ :=
  Matrix.diagonal fun x => if quantumDoubleKLatticePlaquetteHolonomy x v = 1 then 1 else 0

/-- The four-site hole-plaquette Hamiltonian term `I - P_□(v)`.
SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2918–2921. -/
def quantumDoubleKLatticePlaquetteTerm (v : TV) :
    Matrix (QuantumDoubleKLatticeConfig width height G)
      (QuantumDoubleKLatticeConfig width height G) ℂ :=
  1 - quantumDoubleKLatticePlaquetteProjector v

omit [Fact (2 < width)] [Fact (2 < height)] in
theorem quantumDoubleKLatticePlaquetteProjector_isStarProjection (v : TV) :
    IsStarProjection (quantumDoubleKLatticePlaquetteProjector (G := G) v) :=
  isStarProjection_diagonal_ite _

omit [Fact (2 < width)] [Fact (2 < height)] in
theorem quantumDoubleKLatticePlaquetteTerm_isStarProjection (v : TV) :
    IsStarProjection (quantumDoubleKLatticePlaquetteTerm (G := G) v) :=
  (quantumDoubleKLatticePlaquetteProjector_isStarProjection v).one_sub

omit [Fact (2 < width)] [Fact (2 < height)] [Fintype G] in
theorem quantumDoubleKLatticePlaquetteTerm_posSemidef (v : TV) :
    (quantumDoubleKLatticePlaquetteTerm (G := G) v).PosSemidef := by
  have h : quantumDoubleKLatticePlaquetteTerm (width := width) (height := height) (G := G) v =
      Matrix.diagonal fun x =>
        if quantumDoubleKLatticePlaquetteHolonomy x v = 1 then 0 else 1 := by
    ext x y
    simp only [quantumDoubleKLatticePlaquetteTerm, quantumDoubleKLatticePlaquetteProjector,
      Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [h, Matrix.posSemidef_diagonal_iff]
  intro x
  split_ifs <;> simp

private theorem mem_torusPlaquetteRegion_corners (v : TV) :
    v ∈ torusPlaquetteRegion v ∧
      (v.1 + 1, v.2) ∈ torusPlaquetteRegion v ∧
      (v.1 + 1, v.2 + 1) ∈ torusPlaquetteRegion v ∧
      (v.1, v.2 + 1) ∈ torusPlaquetteRegion v := by
  simp [torusPlaquetteRegion, torusPlaquetteWalk, SimpleGraph.Walk.support]

private theorem mem_torusPlaquetteRegion_iff (v w : TV) :
    w ∈ torusPlaquetteRegion v ↔
      w = v ∨ w = (v.1 + 1, v.2) ∨ w = (v.1 + 1, v.2 + 1) ∨ w = (v.1, v.2 + 1) := by
  simp only [torusPlaquetteRegion, torusPlaquetteWalk, SimpleGraph.Walk.support,
    List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- Coordinate identification of the four-site plaquette region with the ordered
four-block tuple `((NW, NE), (SE, SW))`. -/
def quantumDoubleKPlaquetteRegionEquiv (v : TV) :
    ManyBody.RegionConfig (fun _ : TV => G × G × G × G) (torusPlaquetteRegion v) ≃
      QuantumDoubleKPlaquetteConfig G where
  toFun σ :=
    ((σ ⟨(v.1, v.2 + 1), by exact (mem_torusPlaquetteRegion_corners v).2.2.2⟩,
      σ ⟨(v.1 + 1, v.2 + 1), by exact (mem_torusPlaquetteRegion_corners v).2.2.1⟩),
     (σ ⟨(v.1 + 1, v.2), by exact (mem_torusPlaquetteRegion_corners v).2.1⟩,
      σ ⟨v, by exact (mem_torusPlaquetteRegion_corners v).1⟩))
  invFun s w :=
    if w.val = (v.1, v.2 + 1) then s.1.1
    else if w.val = (v.1 + 1, v.2 + 1) then s.1.2
    else if w.val = (v.1 + 1, v.2) then s.2.1
    else s.2.2
  left_inv σ := by
    funext ⟨w, hw⟩
    have h1x : (1 : ZMod width) ≠ 0 := one_ne_zero
    have h1y : (1 : ZMod height) ≠ 0 := one_ne_zero
    rcases (mem_torusPlaquetteRegion_iff v w).mp hw with hw' | hw' | hw' | hw'
    · subst w
      have h1 : v ≠ (v.1, v.2 + 1) := fun h => h1y (by simpa using congrArg Prod.snd h.symm)
      have h2 : v ≠ (v.1 + 1, v.2 + 1) := fun h => h1x (by simpa using congrArg Prod.fst h.symm)
      have h3 : v ≠ (v.1 + 1, v.2) := fun h => h1x (by simpa using congrArg Prod.fst h.symm)
      simp [h1, h2, h3]
    · subst w
      have h1 : (v.1 + 1, v.2) ≠ (v.1, v.2 + 1) := fun h =>
        h1x (by simpa using congrArg Prod.fst h)
      have h2 : (v.1 + 1, v.2) ≠ (v.1 + 1, v.2 + 1) := fun h =>
        h1y (by simpa using congrArg Prod.snd h.symm)
      simp [h1, h2]
    · subst w
      have h1 : (v.1 + 1, v.2 + 1) ≠ (v.1, v.2 + 1) := fun h =>
        h1x (by simpa using congrArg Prod.fst h)
      simp [h1]
    · subst w
      simp
  right_inv s := by
    have h1x : (1 : ZMod width) ≠ 0 := one_ne_zero
    have h1y : (1 : ZMod height) ≠ 0 := one_ne_zero
    have hne1 : (v.1 + 1, v.2 + 1) ≠ (v.1, v.2 + 1) := fun h =>
      h1x (by simpa using congrArg Prod.fst h)
    have hne2 : (v.1 + 1, v.2) ≠ (v.1, v.2 + 1) := fun h =>
      h1x (by simpa using congrArg Prod.fst h)
    have hne3 : (v.1 + 1, v.2) ≠ (v.1 + 1, v.2 + 1) := fun h =>
      h1y (by simpa using congrArg Prod.snd h.symm)
    have hne4 : v ≠ (v.1, v.2 + 1) := fun h =>
      h1y (by simpa using congrArg Prod.snd h.symm)
    have hne5 : v ≠ (v.1 + 1, v.2 + 1) := fun h =>
      h1x (by simpa using congrArg Prod.fst h.symm)
    have hne6 : v ≠ (v.1 + 1, v.2) := fun h =>
      h1x (by simpa using congrArg Prod.fst h.symm)
    rcases s with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp [hne1, hne2, hne3, hne4, hne5, hne6]

omit [Fintype G] in
/-- The full-lattice hole-plaquette term is literally the placement of
`quantumDoubleKPlaquetteTerm` on `torusPlaquetteRegion v`. -/
theorem quantumDoubleKLatticePlaquetteTerm_eq_place (v : TV) :
    quantumDoubleKLatticePlaquetteTerm (G := G) v =
      ManyBody.place (X := fun _ : TV => G × G × G × G) (torusPlaquetteRegion v)
        (Matrix.reindex (quantumDoubleKPlaquetteRegionEquiv v).symm
          (quantumDoubleKPlaquetteRegionEquiv v).symm
          (quantumDoubleKPlaquetteTerm (G := G))) := by
  ext σ τ
  rw [ManyBody.place_apply]
  change (1 - quantumDoubleKLatticePlaquetteProjector v) σ τ = _
  simp only [Matrix.sub_apply, Matrix.one_apply, quantumDoubleKLatticePlaquetteProjector,
    Matrix.diagonal_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    quantumDoubleKPlaquetteTerm, quantumDoubleKPlaquetteProjector]
  by_cases hcompl : ∀ w ∉ torusPlaquetteRegion v, σ w = τ w
  · rw [ite_eq_left hcompl]
    have heq : σ = τ ↔
        quantumDoubleKPlaquetteRegionEquiv v (fun w => σ w.val) =
          quantumDoubleKPlaquetteRegionEquiv v (fun w => τ w.val) := by
      rw [(quantumDoubleKPlaquetteRegionEquiv v).injective.eq_iff]
      refine ⟨fun h => funext fun w => congrFun h w.val, fun h => funext fun w => ?_⟩
      by_cases hw : w ∈ torusPlaquetteRegion v
      · exact congrFun h ⟨w, hw⟩
      · exact hcompl w hw
    simp only [heq]
    rfl
  · rw [ite_eq_right hcompl]
    have hne : σ ≠ τ := fun h => hcompl fun w _ => congrFun h w
    simp [hne]

theorem quantumDoubleKLatticePlaquetteTerm_mem_supportedOperators (v : TV) :
    quantumDoubleKLatticePlaquetteTerm (G := G) v ∈
      ManyBody.supportedOperators (fun _ : TV => G × G × G × G) (torusPlaquetteRegion v) := by
  rw [quantumDoubleKLatticePlaquetteTerm_eq_place]
  exact ManyBody.place_mem_supportedOperators _

/-! ### Family 3: two-site coherent bond-average terms -/

/-- The two vertices incident to a native torus edge `e`. -/
def quantumDoubleKBondSupport (e : E) : Finset TV := {e.val.1, e.val.2}

/-- The full-lattice permutation matrix for a coherent color change `u` on bond `e`. -/
def quantumDoubleKLatticeBondMatrix (e : E) (u : G) :
    Matrix (QuantumDoubleKLatticeConfig width height G)
      (QuantumDoubleKLatticeConfig width height G) ℂ :=
  Matrix.permMatrixHom (quantumDoubleKLatticeBondPermutation e u)

/-- The normalized coherent bond-average projector on native edge `e`.
SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2918–2923, with factor `|G|⁻¹`. -/
noncomputable def quantumDoubleKLatticeBondAverage (e : E) :
    Matrix (QuantumDoubleKLatticeConfig width height G)
      (QuantumDoubleKLatticeConfig width height G) ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ u : G, quantumDoubleKLatticeBondMatrix e u

/-- The two-site coherent bond Hamiltonian term `I - A_e` on native edge `e`.
SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2918–2923. -/
noncomputable def quantumDoubleKLatticeBondTerm (e : E) :
    Matrix (QuantumDoubleKLatticeConfig width height G)
      (QuantumDoubleKLatticeConfig width height G) ℂ :=
  1 - quantumDoubleKLatticeBondAverage e

theorem quantumDoubleKLatticeBondMatrix_mulVec (e : E) (u : G)
    (ψ : QuantumDoubleKLatticeConfig width height G → ℂ) :
    quantumDoubleKLatticeBondMatrix e u *ᵥ ψ =
      fun x => ψ (quantumDoubleKLatticeBondPermutation e u⁻¹ x) := by
  change (quantumDoubleKLatticeBondPermutation e u)⁻¹.permMatrix ℂ *ᵥ ψ = _
  rw [Matrix.permMatrix_mulVec, ← map_inv]
  rfl

theorem quantumDoubleKLatticeBondAverage_isStarProjection (e : E) :
    IsStarProjection (quantumDoubleKLatticeBondAverage (G := G) e) := by
  let ρ : G →* Matrix.unitaryGroup (QuantumDoubleKLatticeConfig width height G) ℂ :=
    { toFun u := ⟨quantumDoubleKLatticeBondMatrix e u,
        (quantumDoubleKLatticeBondPermutation e u)⁻¹.permMatrix_mem_unitaryGroup⟩
      map_one' := Subtype.ext (by
        change Matrix.permMatrixHom (quantumDoubleKLatticeBondPermutation e 1) = 1
        rw [map_one, map_one])
      map_mul' u v := Subtype.ext (by
        change Matrix.permMatrixHom (quantumDoubleKLatticeBondPermutation e (u * v)) = _
        rw [map_mul, map_mul]; rfl) }
  exact Matrix.isStarProjection_inv_card_smul_sum ρ

theorem quantumDoubleKLatticeBondTerm_isStarProjection (e : E) :
    IsStarProjection (quantumDoubleKLatticeBondTerm (G := G) e) :=
  (quantumDoubleKLatticeBondAverage_isStarProjection e).one_sub

theorem quantumDoubleKLatticeBondTerm_posSemidef (e : E) :
    (quantumDoubleKLatticeBondTerm (G := G) e).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp
    (quantumDoubleKLatticeBondTerm_isStarProjection e).nonneg

omit [Fintype G] [DecidableEq G] in
private theorem bondPermutation_eq_self_of_not_mem (e : E) (u : G)
    (x : QuantumDoubleKLatticeConfig width height G) {v : TV}
    (hv : v ∉ quantumDoubleKBondSupport e) :
    quantumDoubleKLatticeBondPermutation e u x v = x v := by
  have hv' : e.val.1 ≠ v ∧ e.val.2 ≠ v := by
    simp only [quantumDoubleKBondSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact ⟨Ne.symm hv.1, Ne.symm hv.2⟩
  refine quantumDoubleKLatticeBondPermutation_spectator e u x v ?_ ?_ ?_ ?_
  · intro h; rcases torusUpEdge_incident v with hi | hi <;> rw [h] at hi <;> tauto
  · intro h; rcases torusRightEdge_incident v with hi | hi <;> rw [h] at hi <;> tauto
  · intro h; rcases torusDownEdge_incident v with hi | hi <;> rw [h] at hi <;> tauto
  · intro h; rcases torusLeftEdge_incident v with hi | hi <;> rw [h] at hi <;> tauto

omit [Fintype G] [DecidableEq G] in
private theorem bondPermutation_apply_site_eq (e : E) (u : G)
    {x y : QuantumDoubleKLatticeConfig width height G} {v : TV} (h : x v = y v) :
    quantumDoubleKLatticeBondPermutation e u x v =
      quantumDoubleKLatticeBondPermutation e u y v := by
  simp [quantumDoubleKLatticeBondPermutation, quantumDoubleKLatticeGaugePermutation,
    quantumDoubleKLatticeGauge, h]

theorem quantumDoubleKLatticeBondMatrix_mem_supportedOperators (e : E) (u : G) :
    quantumDoubleKLatticeBondMatrix (G := G) e u ∈
      ManyBody.supportedOperators (fun _ : TV => G × G × G × G)
        (quantumDoubleKBondSupport e) := by
  have hentry (σ τ : QuantumDoubleKLatticeConfig width height G) :
      quantumDoubleKLatticeBondMatrix e u σ τ =
        if quantumDoubleKLatticeBondPermutation e u⁻¹ σ = τ then 1 else 0 := by
    change ((quantumDoubleKLatticeBondPermutation e u)⁻¹.permMatrix ℂ) σ τ = _
    rw [← map_inv]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  rw [ManyBody.mem_supportedOperators_iff]
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [hentry]
    have hneq : quantumDoubleKLatticeBondPermutation e u⁻¹ σ ≠ τ := by
      intro heq
      have hv' := congrFun heq v
      rw [bondPermutation_eq_self_of_not_mem e u⁻¹ σ hv] at hv'
      exact hne hv'
    exact ite_eq_right hneq
  · rw [hentry, hentry]
    have hiff : quantumDoubleKLatticeBondPermutation e u⁻¹ σ = τ ↔
        quantumDoubleKLatticeBondPermutation e u⁻¹ σ' = τ' := by
      constructor <;> intro heq <;> funext v
      · by_cases hv : v ∈ quantumDoubleKBondSupport e
        · rw [← bondPermutation_apply_site_eq e u⁻¹ (h1 v hv), ← h2 v hv, heq]
        · rw [bondPermutation_eq_self_of_not_mem e u⁻¹ σ' hv, h4 v hv]
      · by_cases hv : v ∈ quantumDoubleKBondSupport e
        · rw [bondPermutation_apply_site_eq e u⁻¹ (h1 v hv), h2 v hv, heq]
        · rw [bondPermutation_eq_self_of_not_mem e u⁻¹ σ hv, h3 v hv]
    simp only [hiff]

theorem quantumDoubleKLatticeBondAverage_mem_supportedOperators (e : E) :
    quantumDoubleKLatticeBondAverage (G := G) e ∈
      ManyBody.supportedOperators (fun _ : TV => G × G × G × G)
        (quantumDoubleKBondSupport e) := by
  unfold quantumDoubleKLatticeBondAverage
  exact Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun u _ =>
    quantumDoubleKLatticeBondMatrix_mem_supportedOperators e u) _

theorem quantumDoubleKLatticeBondTerm_mem_supportedOperators (e : E) :
    quantumDoubleKLatticeBondTerm (G := G) e ∈
      ManyBody.supportedOperators (fun _ : TV => G × G × G × G)
        (quantumDoubleKBondSupport e) :=
  Subalgebra.sub_mem _ (one_mem _) (quantumDoubleKLatticeBondAverage_mem_supportedOperators e)

private theorem right_mem_bondSupport (v : TV) :
    (v.1 + 1, v.2) ∈ quantumDoubleKBondSupport (torusRightEdge v) := by
  simp only [quantumDoubleKBondSupport, Finset.mem_insert, Finset.mem_singleton]
  rcases ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_right v.1 v.2) with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Or.inr h2.symm
  · exact Or.inl h1.symm

/-- Coordinate identification of a horizontal bond's two endpoints `{v, v+(1,0)}`
with the ordered pair `(left, right)`. -/
def quantumDoubleKHorizontalBondEquiv (v : TV) :
    ManyBody.RegionConfig (fun _ : TV => G × G × G × G)
        (quantumDoubleKBondSupport (torusRightEdge v)) ≃
      (G × G × G × G) × (G × G × G × G) where
  toFun σ :=
    (σ ⟨v, by
        have hi := torusRightEdge_incident v
        simp only [quantumDoubleKBondSupport, Finset.mem_insert, Finset.mem_singleton]
        tauto⟩,
     σ ⟨(v.1 + 1, v.2), by exact right_mem_bondSupport v⟩)
  invFun s w := if w.val = v then s.1 else s.2
  left_inv σ := by
    funext ⟨w, hw⟩
    have h1x : (1 : ZMod width) ≠ 0 := one_ne_zero
    have hmem : w = v ∨ w = (v.1 + 1, v.2) := by
      simp only [quantumDoubleKBondSupport, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_right v.1 v.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [torusRightEdge, h1, h2] at hw; exact hw
      · simp only [torusRightEdge, h1, h2] at hw; exact hw.symm
    rcases hmem with hw' | hw'
    · subst hw'; simp
    · subst hw'
      have hne : (v.1 + 1, v.2) ≠ v := fun h => h1x (by simpa using congrArg Prod.fst h)
      simp [hne]
  right_inv s := by
    have h1x : (1 : ZMod width) ≠ 0 := one_ne_zero
    have hne : (v.1 + 1, v.2) ≠ v := fun h => h1x (by simpa using congrArg Prod.fst h)
    rcases s with ⟨a, b⟩
    simp [hne]

/-- On every horizontal edge (including across the periodic seam), the placed
bond term agrees literally with the local two-block `quantumDoubleKBondTerm`. -/
theorem quantumDoubleKLatticeBondTerm_right_eq_place (v : TV) :
    quantumDoubleKLatticeBondTerm (G := G) (torusRightEdge v) =
      ManyBody.place (X := fun _ : TV => G × G × G × G)
        (quantumDoubleKBondSupport (torusRightEdge v))
        (Matrix.reindex (quantumDoubleKHorizontalBondEquiv v).symm
          (quantumDoubleKHorizontalBondEquiv v).symm (quantumDoubleKBondTerm (G := G))) := by
  have hmat (u : G) :
      quantumDoubleKLatticeBondMatrix (G := G) (torusRightEdge v) u =
        ManyBody.place (X := fun _ : TV => G × G × G × G)
          (quantumDoubleKBondSupport (torusRightEdge v))
          (Matrix.reindex (quantumDoubleKHorizontalBondEquiv v).symm
            (quantumDoubleKHorizontalBondEquiv v).symm
            (quantumDoubleKBondMatrix (G := G) u)) := by
    ext σ τ
    rw [ManyBody.place_apply]
    have hL (a b : QuantumDoubleKLatticeConfig width height G) :
        quantumDoubleKLatticeBondMatrix (G := G) (torusRightEdge v) u a b =
          if quantumDoubleKLatticeBondPermutation (torusRightEdge v) u⁻¹ a = b then 1 else 0 := by
      change ((quantumDoubleKLatticeBondPermutation (torusRightEdge v) u)⁻¹.permMatrix ℂ) a b = _
      rw [← map_inv]
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    have hR (a b : (G × G × G × G) × (G × G × G × G)) :
        quantumDoubleKBondMatrix (G := G) u a b =
          if quantumDoubleKBondPermutation u⁻¹ a = b then 1 else 0 := by
      change ((quantumDoubleKBondPermutation u)⁻¹.permMatrix ℂ) a b = _
      rw [← map_inv]
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    rw [hL]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hR]
    by_cases hcompl : ∀ w ∉ quantumDoubleKBondSupport (torusRightEdge v), σ w = τ w
    · rw [ite_eq_left hcompl]
      have hiff : quantumDoubleKLatticeBondPermutation (torusRightEdge v) u⁻¹ σ = τ ↔
          quantumDoubleKBondPermutation u⁻¹
              (quantumDoubleKHorizontalBondEquiv v (fun w => σ w.val)) =
            quantumDoubleKHorizontalBondEquiv v (fun w => τ w.val) := by
        simp only [quantumDoubleKHorizontalBondEquiv, Equiv.coe_fn_mk,
          quantumDoubleKBondPermutation, MonoidHom.coe_mk, OneHom.coe_mk,
          quantumDoubleKBondAction, Prod.mk.injEq]
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · rw [← quantumDoubleKLatticeBondPermutation_right_at_left u⁻¹ σ v, h]
          · rw [← quantumDoubleKLatticeBondPermutation_right_at_right u⁻¹ σ v, h]
        · rintro ⟨hL', hR'⟩
          funext w
          by_cases hw : w ∈ quantumDoubleKBondSupport (torusRightEdge v)
          · have hmem : w = v ∨ w = (v.1 + 1, v.2) := by
              simp only [quantumDoubleKBondSupport, Finset.mem_insert,
                Finset.mem_singleton] at hw
              rcases ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_right v.1 v.2) with
                ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp only [torusRightEdge, h1, h2] at hw; exact hw
              · simp only [torusRightEdge, h1, h2] at hw; exact hw.symm
            rcases hmem with hw' | hw'
            · subst w; rw [quantumDoubleKLatticeBondPermutation_right_at_left]; exact hL'
            · subst w; rw [quantumDoubleKLatticeBondPermutation_right_at_right]; exact hR'
          · rw [bondPermutation_eq_self_of_not_mem _ _ _ hw, hcompl w hw]
      simp only [hiff]
    · rw [ite_eq_right hcompl]
      have hne : quantumDoubleKLatticeBondPermutation (torusRightEdge v) u⁻¹ σ ≠ τ := by
        intro h
        apply hcompl
        intro w hw
        have hw' := congrFun h w
        rwa [bondPermutation_eq_self_of_not_mem _ _ _ hw] at hw'
      exact ite_eq_right hne
  rw [quantumDoubleKLatticeBondTerm, quantumDoubleKLatticeBondAverage,
    quantumDoubleKBondTerm, quantumDoubleKBondAverage]
  simp_rw [hmat, ← ManyBody.place_sum, ← ManyBody.place_smul]
  rw [← ManyBody.place_one (X := fun _ : TV => G × G × G × G)
      (D := quantumDoubleKBondSupport (torusRightEdge v)),
    ← ManyBody.place_sub]
  congr 1
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    (quantumDoubleKHorizontalBondEquiv v).injective.eq_iff]

/-! ### Combined interaction and full-lattice Hamiltonian -/

/-- Index type for the three families of blocked quantum-double terms on the torus:
single-site local constraints (`V`), four-site hole plaquettes (`V`), and two-site
coherent bond terms (`E`). -/
abbrev QuantumDoubleKTermIndex (width height : ℕ) [NeZero width] [NeZero height]
    [Fact (1 < width)] [Fact (1 < height)] :=
  TorusVertex width height ⊕ TorusVertex width height ⊕ Edge (torusGraph width height)

/-- Explicit support of each term in the three-family quantum-double Hamiltonian. -/
def quantumDoubleKTermSupport : QuantumDoubleKTermIndex width height → Finset TV
  | .inl v => {v}
  | .inr (.inl v) => torusPlaquetteRegion v
  | .inr (.inr e) => quantumDoubleKBondSupport e

/-- The full-lattice blocked quantum-double interaction on the `width × height` torus.
SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2918–2923. -/
noncomputable def quantumDoubleKInteraction (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (width height : ℕ) [NeZero width] [NeZero height] [Fact (2 < width)] [Fact (2 < height)] :
    ManyBody.Interaction (fun _ : TorusVertex width height => G × G × G × G)
      (quantumDoubleKTermSupport (width := width) (height := height)) where
  term
    | .inl v => quantumDoubleKLatticeLocalTerm v
    | .inr (.inl v) => quantumDoubleKLatticePlaquetteTerm v
    | .inr (.inr e) => quantumDoubleKLatticeBondTerm e
  mem
    | .inl v => quantumDoubleKLatticeLocalTerm_mem_supportedOperators v
    | .inr (.inl v) => quantumDoubleKLatticePlaquetteTerm_mem_supportedOperators v
    | .inr (.inr e) => quantumDoubleKLatticeBondTerm_mem_supportedOperators e

/-- The full-lattice blocked quantum-double Hamiltonian `H = ∑ h_local + ∑ h_plaq + ∑ h_bond`.
SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2918–2923. -/
noncomputable def quantumDoubleKHamiltonian (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (width height : ℕ) [NeZero width] [NeZero height] [Fact (2 < width)] [Fact (2 < height)] :
    Matrix (QuantumDoubleKLatticeConfig width height G)
      (QuantumDoubleKLatticeConfig width height G) ℂ :=
  (quantumDoubleKInteraction G width height).hamiltonian

theorem quantumDoubleKHamiltonian_eq_sum :
    quantumDoubleKHamiltonian G width height =
      (∑ v : TV, quantumDoubleKLatticeLocalTerm v) +
        ((∑ v : TV, quantumDoubleKLatticePlaquetteTerm v) +
          ∑ e : E, quantumDoubleKLatticeBondTerm e) := by
  simp [quantumDoubleKHamiltonian, ManyBody.LocalInteraction.hamiltonian, quantumDoubleKInteraction,
    Fintype.sum_sum_type]

theorem quantumDoubleKInteraction_isStarProjection (i : QuantumDoubleKTermIndex width height) :
    IsStarProjection ((quantumDoubleKInteraction G width height).term i) := by
  rcases i with v | v | e
  · exact quantumDoubleKLatticeLocalTerm_isStarProjection v
  · exact quantumDoubleKLatticePlaquetteTerm_isStarProjection v
  · exact quantumDoubleKLatticeBondTerm_isStarProjection e

theorem quantumDoubleKInteraction_posSemidef (i : QuantumDoubleKTermIndex width height) :
    ((quantumDoubleKInteraction G width height).term i).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (quantumDoubleKInteraction_isStarProjection i).nonneg

/-! ### Pairwise commutation of all placed Hamiltonian terms -/

theorem quantumDoubleKLatticeLocalProjector_commute_bondMatrix (v : TV) (e : E) (u : G) :
    Commute (quantumDoubleKLatticeLocalProjector (G := G) v)
      (quantumDoubleKLatticeBondMatrix e u) := by
  change Commute _ ((quantumDoubleKLatticeBondPermutation e u)⁻¹.permMatrix ℂ)
  apply Matrix.commute_permMatrix_of_entry_invariant
  intro x y
  have hi : (quantumDoubleKLatticeBondPermutation e u)⁻¹ =
      quantumDoubleKLatticeBondPermutation e u⁻¹ := (map_inv _ _).symm
  rw [hi]
  simp only [quantumDoubleKLatticeLocalProjector, Matrix.diagonal_apply,
    (quantumDoubleKLatticeBondPermutation e u⁻¹).injective.eq_iff]
  change (if x = y then
    if quantumDoubleKHolonomy (quantumDoubleKLatticeGauge (Pi.mulSingle e u⁻¹) x v) = 1
      then (1 : ℂ) else 0 else 0) = _
  simp only [quantumDoubleKHolonomy_latticeGauge_eq_one_iff]

theorem quantumDoubleKLatticeLocalTerm_commute_bondTerm (v : TV) (e : E) :
    Commute (quantumDoubleKLatticeLocalTerm (G := G) v)
      (quantumDoubleKLatticeBondTerm e) := by
  have havg : Commute (quantumDoubleKLatticeLocalProjector (G := G) v)
      (quantumDoubleKLatticeBondAverage e) := by
    unfold quantumDoubleKLatticeBondAverage
    exact Commute.smul_right
      (Commute.sum_right _ _ _ fun u _ =>
        quantumDoubleKLatticeLocalProjector_commute_bondMatrix v e u) _
  exact (Commute.one_left _ |>.sub_left (Commute.one_right _)).sub_right
    ((Commute.one_left _).sub_left havg)

theorem quantumDoubleKLatticePlaquetteProjector_commute_bondMatrix (v : TV) (e : E) (u : G) :
    Commute (quantumDoubleKLatticePlaquetteProjector (G := G) v)
      (quantumDoubleKLatticeBondMatrix e u) := by
  change Commute _ ((quantumDoubleKLatticeBondPermutation e u)⁻¹.permMatrix ℂ)
  apply Matrix.commute_permMatrix_of_entry_invariant
  intro x y
  have hi : (quantumDoubleKLatticeBondPermutation e u)⁻¹ =
      quantumDoubleKLatticeBondPermutation e u⁻¹ := (map_inv _ _).symm
  rw [hi]
  simp only [quantumDoubleKLatticePlaquetteProjector, Matrix.diagonal_apply,
    (quantumDoubleKLatticeBondPermutation e u⁻¹).injective.eq_iff]
  change (if x = y then
    if quantumDoubleKLatticePlaquetteHolonomy
        (quantumDoubleKLatticeGauge (Pi.mulSingle e u⁻¹) x) v = 1
      then (1 : ℂ) else 0 else 0) = _
  simp only [quantumDoubleKLatticePlaquetteHolonomy_gauge_eq_one_iff]

theorem quantumDoubleKLatticePlaquetteTerm_commute_bondTerm (v : TV) (e : E) :
    Commute (quantumDoubleKLatticePlaquetteTerm (G := G) v)
      (quantumDoubleKLatticeBondTerm e) := by
  have havg : Commute (quantumDoubleKLatticePlaquetteProjector (G := G) v)
      (quantumDoubleKLatticeBondAverage e) := by
    unfold quantumDoubleKLatticeBondAverage
    exact Commute.smul_right
      (Commute.sum_right _ _ _ fun u _ =>
        quantumDoubleKLatticePlaquetteProjector_commute_bondMatrix v e u) _
  exact (Commute.one_left _ |>.sub_left (Commute.one_right _)).sub_right
    ((Commute.one_left _).sub_left havg)

theorem quantumDoubleKLatticeBondTerm_commute (e f : E) :
    Commute (quantumDoubleKLatticeBondTerm (G := G) e)
      (quantumDoubleKLatticeBondTerm f) := by
  by_cases hef : e = f
  · subst hef; exact Commute.refl _
  · have havg : Commute (quantumDoubleKLatticeBondAverage (G := G) e)
        (quantumDoubleKLatticeBondAverage f) := by
      unfold quantumDoubleKLatticeBondAverage
      apply Commute.smul_left
      apply Commute.smul_right
      apply Commute.sum_left
      intro u _
      apply Commute.sum_right
      intro w _
      exact (quantumDoubleKLatticeBondPermutation_commute hef u w).map Matrix.permMatrixHom
    exact (Commute.one_left _ |>.sub_left (Commute.one_right _)).sub_right
      ((Commute.one_left _).sub_left havg)

/-- Every pair of placed terms in the full-lattice quantum-double Hamiltonian
commutes on the full ambient four-spin space, for arbitrary nonabelian `G` and
without any flatness restriction. SCP10, arXiv:1001.3807v3, lines 2918–2923. -/
theorem quantumDoubleKInteraction_commute (i j : QuantumDoubleKTermIndex width height) :
    Commute ((quantumDoubleKInteraction G width height).term i)
      ((quantumDoubleKInteraction G width height).term j) := by
  have hdiag (p q : QuantumDoubleKLatticeConfig width height G → Prop)
      [DecidablePred p] [DecidablePred q] :
      Commute (1 - Matrix.diagonal fun x => if p x then (1 : ℂ) else 0)
        (1 - Matrix.diagonal fun x => if q x then (1 : ℂ) else 0) := by
    have hd : Commute (Matrix.diagonal fun x => if p x then (1 : ℂ) else 0)
        (Matrix.diagonal fun x => if q x then (1 : ℂ) else 0) := by
      rw [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext x; exact mul_comm _ _
    exact (Commute.one_left _ |>.sub_left (Commute.one_right _)).sub_right
      ((Commute.one_left _).sub_left hd)
  rcases i with v | v | e <;> rcases j with w | w | f
  · exact hdiag _ _
  · exact hdiag _ _
  · exact quantumDoubleKLatticeLocalTerm_commute_bondTerm v f
  · exact hdiag _ _
  · exact hdiag _ _
  · exact quantumDoubleKLatticePlaquetteTerm_commute_bondTerm v f
  · exact (quantumDoubleKLatticeLocalTerm_commute_bondTerm w e).symm
  · exact (quantumDoubleKLatticePlaquetteTerm_commute_bondTerm w e).symm
  · exact quantumDoubleKLatticeBondTerm_commute e f

/-! ### Common kernel characterization via flatness and gauge invariance -/

/-- A full-lattice physical configuration is flat when every local four-spin
holonomy and every four-block hole holonomy equals `1`. -/
def IsQuantumDoubleKFlat (x : QuantumDoubleKLatticeConfig width height G) : Prop :=
  (∀ v : TV, quantumDoubleKHolonomy (x v) = 1) ∧
    (∀ v : TV, quantumDoubleKLatticePlaquetteHolonomy x v = 1)

omit [Fintype G] [DecidableEq G] in
theorem isQuantumDoubleKFlat_latticeGauge_iff (u : E → G)
    (x : QuantumDoubleKLatticeConfig width height G) :
    IsQuantumDoubleKFlat (quantumDoubleKLatticeGauge u x) ↔ IsQuantumDoubleKFlat x := by
  simp only [IsQuantumDoubleKFlat, quantumDoubleKHolonomy_latticeGauge_eq_one_iff,
    quantumDoubleKLatticePlaquetteHolonomy_gauge_eq_one_iff]

theorem quantumDoubleKLatticeBondAverage_mulVec_eq_self_iff (e : E)
    (ψ : QuantumDoubleKLatticeConfig width height G → ℂ) :
    quantumDoubleKLatticeBondAverage e *ᵥ ψ = ψ ↔
      ∀ u x, ψ (quantumDoubleKLatticeBondPermutation e u x) = ψ x := by
  let := Representation.invertibleFintypeCardComplex (G := G)
  let ρ := (Matrix.permMatrixHom (R := ℂ)).comp
    (quantumDoubleKLatticeBondPermutation (width := width) (height := height) (G := G) e)
  let σ : Representation ℂ G (QuantumDoubleKLatticeConfig width height G → ℂ) :=
    Matrix.toLinAlgEquiv'.toMonoidHom.comp ρ
  have havg : σ.averageMap ψ = quantumDoubleKLatticeBondAverage e *ᵥ ψ := by
    rw [Representation.averageMap_apply_eq_sum]
    change (⅟(Fintype.card G : ℂ)) • ∑ u, quantumDoubleKLatticeBondMatrix e u *ᵥ ψ = _
    rw [invOf_eq_inv, quantumDoubleKLatticeBondAverage, Matrix.smul_mulVec, Matrix.sum_mulVec]
  rw [← havg]
  constructor
  · intro h u x
    have hf := σ.averageMap_invariant ψ u⁻¹
    rw [h] at hf
    change quantumDoubleKLatticeBondMatrix e u⁻¹ *ᵥ ψ = ψ at hf
    rw [quantumDoubleKLatticeBondMatrix_mulVec, inv_inv] at hf
    exact congrFun hf x
  · intro h
    apply σ.averageMap_id
    intro u
    change quantumDoubleKLatticeBondMatrix e u *ᵥ ψ = ψ
    rw [quantumDoubleKLatticeBondMatrix_mulVec]
    exact funext (h u⁻¹)

omit [Fintype G] [DecidableEq G] in
/-- Invariance under the coherent actions of the bonds in `S` implies invariance under every bond
color change that is trivial outside `S`. -/
theorem latticeGauge_eq_of_forall_bondPermutation {S : Set E}
    {ψ : QuantumDoubleKLatticeConfig width height G → ℂ}
    (h : ∀ e ∈ S, ∀ u x, ψ (quantumDoubleKLatticeBondPermutation e u x) = ψ x) {u : E → G}
    (hu : ∀ e ∉ S, u e = 1) (x : QuantumDoubleKLatticeConfig width height G) :
    ψ (quantumDoubleKLatticeGauge u x) = ψ x := by
  classical
  induction hn : (Finset.univ.filter fun e : E => u e ≠ 1).card generalizing u x with
  | zero =>
    have hu : u = 1 := by
      funext e
      by_contra hne
      have hmem : e ∈ Finset.univ.filter fun e : E => u e ≠ 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact absurd (Finset.card_pos.mpr ⟨e, hmem⟩) (by omega)
    subst hu
    simp
  | succ n ih =>
    have hpos : (Finset.univ.filter fun e : E => u e ≠ 1).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hpos
    have hene : u e ≠ 1 := (Finset.mem_filter.mp he).2
    have heS : e ∈ S := by_contra fun h => hene (hu e h)
    let u' : E → G := Function.update u e 1
    have hmul : u = Pi.mulSingle e (u e) * u' := by
      funext f
      by_cases hfe : f = e
      · subst hfe; simp [u']
      · simp [u', hfe]
    have hfilt : (Finset.univ.filter fun f : E => u' f ≠ 1) =
        (Finset.univ.filter fun f : E => u f ≠ 1).erase e := by
      ext f
      by_cases hfe : f = e
      · subst hfe; simp [u']
      · simp [u', hfe]
    have hcard : (Finset.univ.filter fun f : E => u' f ≠ 1).card = n := by
      rw [hfilt, Finset.card_erase_of_mem he, hn]
      omega
    have hu' : ∀ f ∉ S, u' f = 1 := fun f hf => by
      have hfe : f ≠ e := fun h => hf (h ▸ heS)
      simp [u', hfe, hu f hf]
    rw [hmul, quantumDoubleKLatticeGauge_mul]
    exact (h e heS (u e) (quantumDoubleKLatticeGauge u' x)).trans (ih hu' x hcard)

omit [Fintype G] [DecidableEq G] in
/-- Invariance under all single-bond coherent actions is equivalent to invariance
under the full edge-gauge group `E → G`. -/
theorem forall_latticeGauge_eq_iff_forall_bondPermutation
    (ψ : QuantumDoubleKLatticeConfig width height G → ℂ) :
    (∀ u : E → G, ∀ x, ψ (quantumDoubleKLatticeGauge u x) = ψ x) ↔
      ∀ e : E, ∀ u : G, ∀ x, ψ (quantumDoubleKLatticeBondPermutation e u x) = ψ x := by
  classical
  exact ⟨fun h e u x => h (Pi.mulSingle e u) x, fun h u x =>
    latticeGauge_eq_of_forall_bondPermutation (S := Set.univ) (fun e _ => h e)
      (fun e he => (he (Set.mem_univ e)).elim) x⟩

omit [Fact (2 < width)] [Fact (2 < height)] in
/-- The local term at `v` annihilates the functions that vanish where the local holonomy at `v` is
not one. -/
theorem quantumDoubleKLatticeLocalTerm_mulVec_eq_zero_iff (v : TV)
    (ψ : QuantumDoubleKLatticeConfig width height G → ℂ) :
    quantumDoubleKLatticeLocalTerm v *ᵥ ψ = 0 ↔
      ∀ x, quantumDoubleKHolonomy (x v) ≠ 1 → ψ x = 0 := by
  rw [quantumDoubleKLatticeLocalTerm, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
    eq_comm, funext_iff]
  refine forall_congr' fun x => ?_
  simp only [quantumDoubleKLatticeLocalProjector, Matrix.mulVec_diagonal]
  split_ifs with hx <;> simp [hx, eq_comm]

omit [Fact (2 < width)] [Fact (2 < height)] in
/-- The plaquette term at `v` annihilates the functions that vanish where the plaquette holonomy at
`v` is not one. -/
theorem quantumDoubleKLatticePlaquetteTerm_mulVec_eq_zero_iff (v : TV)
    (ψ : QuantumDoubleKLatticeConfig width height G → ℂ) :
    quantumDoubleKLatticePlaquetteTerm v *ᵥ ψ = 0 ↔
      ∀ x, quantumDoubleKLatticePlaquetteHolonomy x v ≠ 1 → ψ x = 0 := by
  rw [quantumDoubleKLatticePlaquetteTerm, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
    eq_comm, funext_iff]
  refine forall_congr' fun x => ?_
  simp only [quantumDoubleKLatticePlaquetteProjector, Matrix.mulVec_diagonal]
  split_ifs with hx <;> simp [hx, eq_comm]

/-- The bond term at `e` annihilates the functions that are invariant under the coherent action of
the bond. -/
theorem quantumDoubleKLatticeBondTerm_mulVec_eq_zero_iff (e : E)
    (ψ : QuantumDoubleKLatticeConfig width height G → ℂ) :
    quantumDoubleKLatticeBondTerm e *ᵥ ψ = 0 ↔
      ∀ u x, ψ (quantumDoubleKLatticeBondPermutation e u x) = ψ x := by
  rw [quantumDoubleKLatticeBondTerm, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
    eq_comm, quantumDoubleKLatticeBondAverage_mulVec_eq_self_iff]

/-- Exact characterization of the common kernel of the three-family full-lattice
quantum-double Hamiltonian: flat support and invariance under all bond color changes.
SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2918–2923. -/
theorem mem_ker_quantumDoubleKHamiltonian_iff
    (ψ : QuantumDoubleKLatticeConfig width height G → ℂ) :
    ψ ∈ (Matrix.mulVecLin (quantumDoubleKHamiltonian G width height)).ker ↔
      (∀ x, ¬ IsQuantumDoubleKFlat x → ψ x = 0) ∧
        ∀ u : E → G, ∀ x, ψ (quantumDoubleKLatticeGauge u x) = ψ x := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, quantumDoubleKHamiltonian,
    ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff
      (fun i => quantumDoubleKInteraction_posSemidef i)]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, (forall_latticeGauge_eq_iff_forall_bondPermutation ψ).mpr fun e => ?_⟩
    · simp only [IsQuantumDoubleKFlat, not_and_or, not_forall] at hx
      rcases hx with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact (quantumDoubleKLatticeLocalTerm_mulVec_eq_zero_iff v ψ).mp (h (.inl v)) x hv
      · exact (quantumDoubleKLatticePlaquetteTerm_mulVec_eq_zero_iff v ψ).mp
          (h (.inr (.inl v))) x hv
    · exact (quantumDoubleKLatticeBondTerm_mulVec_eq_zero_iff e ψ).mp (h (.inr (.inr e)))
  · rintro ⟨hflat, hgauge⟩ i
    rcases i with v | v | e
    · exact (quantumDoubleKLatticeLocalTerm_mulVec_eq_zero_iff v ψ).mpr fun x hv =>
        hflat x fun hf => hv (hf.1 v)
    · exact (quantumDoubleKLatticePlaquetteTerm_mulVec_eq_zero_iff v ψ).mpr fun x hv =>
        hflat x fun hf => hv (hf.2 v)
    · exact (quantumDoubleKLatticeBondTerm_mulVec_eq_zero_iff e ψ).mpr
        ((forall_latticeGauge_eq_iff_forall_bondPermutation ψ).mp hgauge e)

end Terms

end TNLean.PEPS
