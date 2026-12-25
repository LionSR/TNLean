/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.TorusBox
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleLatticeHamiltonian
import QICLean.ManyBody.Hamiltonian.Stability.CommutingGauge
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.ManyBody.Sites.Lattice.TorusConnection
import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleTorusHolonomy

/-!
# Local topological quantum order of the quantum double models

Let `G` be a finite group, not necessarily abelian. The ground states of the blocked quantum double
on a region `B` of the torus are the functions on the configurations that vanish off the
configurations that are flat in `B`, and are invariant under the changes of the bond colors in `B`.
Here it is proved that the compression of an operator on a box of radius `r` to the ground space of
a region that contains the box of radius `r + 2` is a multiple of the identity. By
`ManyBody.exists_compression_eq_smul_of_gauge` this follows from two facts about configurations that
are flat in `B`:

* if they agree outside the box of radius `r`, they differ by a change of the colors of the bonds
  inside this box, and
* any two of them can be made to agree on the box of radius `r` by a change of bond colors in `B`.

The horizontal and vertical transports of a configuration that is flat in `B` form a flat connection
with values in `G`, so both facts follow from the corresponding facts on flat connections. The left
bonds of the blocks are the vertices of the lattice of this connection, and the colors of the up
bonds are determined by those of the left bonds.

## Main results

* `TNLean.PEPS.exists_compression_quantumDoubleKInteraction` — local topological quantum order.
* `TNLean.PEPS.isUniformlyLocal_quantumDoubleKInteraction` — locality with constants that depend
  neither on the size of the torus nor on the group.

## References

* S. X. Cui, D. Ding, X. Han, G. Penington, D. Ranard, B. C. Rayhaun and Z. Shangnan, *Kitaev's
  quantum double model as an error correcting code*, arXiv:1908.02829.
* N. Schuch, I. Cirac and D. Pérez-García, *PEPS as ground states: degeneracy and topology*,
  arXiv:1001.3807v3, Eq. 7.10.
-/

public section

open ManyBody (Edge IsNear torusBox mem_torusBox torusBoxGraph graphBall supportedOperators)

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local notation "TV" => TorusVertex width height
local notation "E" => Edge (torusGraph width height)

variable {G : Type*} [Group G]

/-! ### Configurations that are flat in a region -/

/-- The configurations whose local and plaquette holonomies in the region `B` are one. -/
private def regionFlat (G : Type*) [Group G] (B : Finset TV) :
    Set (QuantumDoubleKLatticeConfig width height G) :=
  {x | (∀ v ∈ B, quantumDoubleKHolonomy (x v) = 1) ∧
    ∀ v, torusPlaquetteRegion v ⊆ B → quantumDoubleKLatticePlaquetteHolonomy x v = 1}

/-- The changes of the colors of the bonds in the region `B`. -/
private def regionGauge (G : Type*) [Group G] (B : Finset TV) : Subgroup (E → G) where
  carrier := {u | ∀ e, ¬ quantumDoubleKBondSupport e ⊆ B → u e = 1}
  one_mem' _ _ := rfl
  mul_mem' hu hw e he := by rw [Pi.mul_apply, hu e he, hw e he, mul_one]
  inv_mem' hu e he := by rw [Pi.inv_apply, hu e he, inv_one]

private theorem latticeGauge_mem_regionFlat_iff (B : Finset TV) (u : E → G)
    (x : QuantumDoubleKLatticeConfig width height G) :
    quantumDoubleKLatticeGauge u x ∈ regionFlat G B ↔ x ∈ regionFlat G B := by
  simp only [regionFlat, Set.mem_ofPred_eq, quantumDoubleKHolonomy_latticeGauge_eq_one_iff,
    quantumDoubleKLatticePlaquetteHolonomy_gauge_eq_one_iff]

/-! ### Geometry of the terms -/

private theorem isNear_neg_one {n : ℕ} : IsNear 1 (-1 : ZMod n) :=
  ManyBody.isNear_neg.mpr ManyBody.isNear_one

private theorem mem_plaquetteRegion_iff (v w : TV) :
    w ∈ torusPlaquetteRegion v ↔
      (w.1 = v.1 ∨ w.1 = v.1 + 1) ∧ (w.2 = v.2 ∨ w.2 = v.2 + 1) := by
  simp only [torusPlaquetteRegion, torusPlaquetteWalk, SimpleGraph.Walk.support,
    List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff]
  tauto

private theorem bondSupport_right (v : TV) :
    quantumDoubleKBondSupport (torusRightEdge v) = {v, (v.1 + 1, v.2)} := by
  rcases ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_right v.1 v.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [quantumDoubleKBondSupport, torusRightEdge, h1, h2]
  · simp only [quantumDoubleKBondSupport, torusRightEdge, h1, h2, Finset.pair_comm]

private theorem bondSupport_up (v : TV) :
    quantumDoubleKBondSupport (torusUpEdge v) = {v, (v.1, v.2 + 1)} := by
  rcases ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_up v.1 v.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [quantumDoubleKBondSupport, torusUpEdge, h1, h2]
  · simp only [quantumDoubleKBondSupport, torusUpEdge, h1, h2, Finset.pair_comm]

/-- Two sites of a bond differ by at most one in each coordinate. -/
private theorem isNear_of_mem_bondSupport {e : E} {v w : TV} (hv : v ∈ quantumDoubleKBondSupport e)
    (hw : w ∈ quantumDoubleKBondSupport e) :
    IsNear 1 (w.1 - v.1) ∧ IsNear 1 (w.2 - v.2) := by
  obtain ⟨z | z, rfl⟩ := torusEdgeEquiv.surjective e
  · change v ∈ quantumDoubleKBondSupport (torusRightEdge z) at hv
    change w ∈ quantumDoubleKBondSupport (torusRightEdge z) at hw
    rw [bondSupport_right, Finset.mem_insert, Finset.mem_singleton] at hv hw
    obtain rfl | rfl := hv <;> obtain rfl | rfl := hw <;>
      simp [ManyBody.isNear_one, isNear_neg_one]
  · change v ∈ quantumDoubleKBondSupport (torusUpEdge z) at hv
    change w ∈ quantumDoubleKBondSupport (torusUpEdge z) at hw
    rw [bondSupport_up, Finset.mem_insert, Finset.mem_singleton] at hv hw
    obtain rfl | rfl := hv <;> obtain rfl | rfl := hw <;>
      simp [ManyBody.isNear_one, isNear_neg_one]

/-- The four bonds at a site. -/
private theorem mem_bondSupport_iff {e : E} {v : TV} :
    v ∈ quantumDoubleKBondSupport e ↔ e = torusUpEdge v ∨ e = torusRightEdge v ∨
      e = torusDownEdge v ∨ e = torusLeftEdge v := by
  constructor
  · obtain ⟨z | z, rfl⟩ := torusEdgeEquiv.surjective e
    · change v ∈ quantumDoubleKBondSupport (torusRightEdge z) → torusRightEdge z = _ ∨
        torusRightEdge z = _ ∨ torusRightEdge z = _ ∨ torusRightEdge z = _
      rw [bondSupport_right, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · simp
      · simp [torusLeftEdge]
    · change v ∈ quantumDoubleKBondSupport (torusUpEdge z) → torusUpEdge z = _ ∨
        torusUpEdge z = _ ∨ torusUpEdge z = _ ∨ torusUpEdge z = _
      rw [bondSupport_up, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · simp
      · simp [torusDownEdge]
  · rintro (rfl | rfl | rfl | rfl)
    · simp [bondSupport_up]
    · simp [bondSupport_right]
    · simp [torusDownEdge, bondSupport_up]
    · simp [torusLeftEdge, bondSupport_right]

/-! ### Changes of bond colors from gauge transformations of the transports -/

/-- The bond colors determined by the colors `g` of the left bonds and by the requirement that the
fourth spin of every block of `σ` becomes that of `τ`. -/
private noncomputable def bondColors (σ τ : QuantumDoubleKLatticeConfig width height G)
    (g : TV → G) (e : E) : G :=
  match torusEdgeEquiv.symm e with
  | .inl w => g (w.1 + 1, w.2)
  | .inr w => (τ w).2.2.2⁻¹ * g w * (σ w).2.2.2

private theorem bondColors_right (σ τ : QuantumDoubleKLatticeConfig width height G) (g : TV → G)
    (v : TV) : bondColors σ τ g (torusRightEdge v) = g (v.1 + 1, v.2) := by
  rw [bondColors, show torusRightEdge v = torusEdgeEquiv (.inl v) from rfl,
    Equiv.symm_apply_apply]

private theorem bondColors_up (σ τ : QuantumDoubleKLatticeConfig width height G) (g : TV → G)
    (v : TV) : bondColors σ τ g (torusUpEdge v) = (τ v).2.2.2⁻¹ * g v * (σ v).2.2.2 := by
  rw [bondColors, show torusUpEdge v = torusEdgeEquiv (.inr v) from rfl, Equiv.symm_apply_apply]

private theorem bondColors_left (σ τ : QuantumDoubleKLatticeConfig width height G) (g : TV → G)
    (v : TV) : bondColors σ τ g (torusLeftEdge v) = g v := by
  rw [torusLeftEdge, bondColors_right]
  simp

/-- `g` transforms the horizontal transport of `σ` at `v` into that of `τ`. -/
private abbrev RowRel (σ τ : QuantumDoubleKLatticeConfig width height G) (g : TV → G) (v : TV) :
    Prop :=
  quantumDoubleKRowTransport τ v = g (v.1 + 1, v.2) * quantumDoubleKRowTransport σ v * (g v)⁻¹

/-- `g` transforms the vertical transport of `σ` at `v` into that of `τ`. -/
private abbrev ColRel (σ τ : QuantumDoubleKLatticeConfig width height G) (g : TV → G) (v : TV) :
    Prop :=
  quantumDoubleKColTransport τ v = g (v.1, v.2 + 1) * quantumDoubleKColTransport σ v * (g v)⁻¹

/-- The color of the down bond, expressed by the third spins of the block. -/
private theorem bondColors_down {σ τ : QuantumDoubleKLatticeConfig width height G} {g : TV → G}
    {v : TV} (h : ColRel σ τ g (v.1, v.2 - 1)) :
    bondColors σ τ g (torusDownEdge v) = (τ v).2.2.1 * g v * (σ v).2.2.1⁻¹ := by
  rw [torusDownEdge, bondColors_up]
  simp only [ColRel, quantumDoubleKColTransport, sub_add_cancel] at h
  rw [eq_mul_inv_iff_mul_eq] at h
  have h1 : (τ (v.1, v.2 - 1)).2.2.2⁻¹ * g (v.1, v.2 - 1) =
      (τ v).2.2.1 * (g v * ((σ v).2.2.1⁻¹ * (σ (v.1, v.2 - 1)).2.2.2⁻¹)) := by
    rw [← h]; group
  rw [h1]; group

/-- If the local holonomies of `σ` and `τ` at `v` are one and `g` transforms the transports along
the edges at `v`, the bond colors carry the spins of `σ` at `v` to those of `τ`. -/
private theorem latticeGauge_bondColors {σ τ : QuantumDoubleKLatticeConfig width height G}
    {g : TV → G} {v : TV} (hσ : quantumDoubleKHolonomy (σ v) = 1)
    (hτ : quantumDoubleKHolonomy (τ v) = 1) (hrow : RowRel σ τ g v)
    (hcol : ColRel σ τ g (v.1, v.2 - 1)) :
    quantumDoubleKLatticeGauge (bondColors σ τ g) σ v = τ v := by
  have hr : g (v.1 + 1, v.2) =
      (τ v).1⁻¹ * (τ v).2.2.2⁻¹ * g v * (σ v).2.2.2 * (σ v).1 := by
    simp only [RowRel, quantumDoubleKRowTransport] at hrow
    rw [hrow]; group
  have h2 (s : G × G × G × G) (h : quantumDoubleKHolonomy s = 1) :
      s.2.1 = s.1⁻¹ * s.2.2.2⁻¹ * s.2.2.1⁻¹ := by
    rw [quantumDoubleKHolonomy] at h
    have h3 : s.2.1 * (s.2.2.1 * s.2.2.2) = s.1⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← h]; group)
    rw [← h3]; group
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change bondColors σ τ g _ * _ * (bondColors σ τ g _)⁻¹ = _
    rw [bondColors_up, bondColors_right, hr]; group
  · change bondColors σ τ g _ * _ * (bondColors σ τ g _)⁻¹ = _
    rw [bondColors_down hcol, bondColors_right, hr, h2 _ hσ, h2 _ hτ]; group
  · change bondColors σ τ g _ * _ * (bondColors σ τ g _)⁻¹ = _
    rw [bondColors_down hcol, bondColors_left]; group
  · change bondColors σ τ g _ * _ * (bondColors σ τ g _)⁻¹ = _
    rw [bondColors_up, bondColors_left]; group

/-- The transports of a configuration that is flat in `B` are flat at the plaquettes with all
corners in a box contained in `B`. -/
private theorem isFlatAt_of_mem_regionFlat {B : Finset TV} {x : TV} {R : ℕ}
    (hB : torusBox id x R ⊆ B) {σ : QuantumDoubleKLatticeConfig width height G}
    (hσ : σ ∈ regionFlat G B) {p : TV} (h1 : IsNear R (p.1 - x.1)) (h2 : IsNear R (p.1 + 1 - x.1))
    (h3 : IsNear R (p.2 - x.2)) (h4 : IsNear R (p.2 + 1 - x.2)) :
    ManyBody.IsFlatAt (quantumDoubleKRowTransport σ) (quantumDoubleKColTransport σ) p := by
  refine (quantumDoubleKLatticePlaquetteHolonomy_eq_one_iff
    (hσ.1 _ (hB (mem_torusBox.mpr ⟨h1, h4⟩)))).mp (hσ.2 p fun w hw => hB (mem_torusBox.mpr ?_))
  obtain ⟨h5 | h5, h6 | h6⟩ := (mem_plaquetteRegion_iff p w).mp hw <;>
    exact ⟨by rwa [id, h5], by rwa [id, h6]⟩

/-! ### The two facts about flat configurations -/

/-- If a residue is not within `r` of zero, one of its neighbours is not within `r + 1`. -/
private theorem not_isNear_add_or_sub {n r : ℕ} (hn : 2 * r + 5 ≤ n) {t : ZMod n}
    (h : ¬ IsNear r t) : ¬ IsNear (r + 1) (t + 1) ∨ ¬ IsNear (r + 1) (t - 1) := by
  by_contra! h1
  obtain ⟨a, ha1, ha2, ha⟩ := h1.1.exists_intCast
  obtain ⟨b, hb1, hb2, hb⟩ := h1.2.exists_intCast
  obtain ⟨c, hc⟩ : (n : ℤ) ∣ a - b - 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha, hb]; ring
  have hc0 : c = 0 := by
    by_contra hne
    have h2 : (n : ℤ) ≤ |a - b - 2| := by
      rw [hc, abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hne)
    have h3 : |a - b - 2| ≤ 2 * r + 4 := abs_le.mpr ⟨by omega, by omega⟩
    omega
  rw [hc0, mul_zero] at hc
  refine h ?_
  have h2 : t = ((b + 1 : ℤ) : ZMod n) := by push_cast; rw [hb]; ring
  rw [h2]
  exact ManyBody.isNear_intCast (m := b + 1) (by omega)

/-- **Flat configurations that agree outside a box.** Two configurations that are flat in a region
containing the box of radius `r + 2` and agree outside the box of radius `r` differ by a change of
the colors of the bonds in this box. -/
private theorem exists_regionGauge_eq {B : Finset TV} {x : TV} {r : ℕ} (hw : 2 * r + 5 ≤ width)
    (hh : 2 * r + 5 ≤ height) (hB : torusBox id x (r + 2) ⊆ B)
    {σ τ : QuantumDoubleKLatticeConfig width height G} (hσ : σ ∈ regionFlat G B)
    (hτ : τ ∈ regionFlat G B) (h : ∀ v ∉ torusBox id x r, σ v = τ v) :
    ∃ u ∈ regionGauge G B, quantumDoubleKLatticeGauge u σ = τ ∧
      ∀ ρ, ∀ v ∉ torusBox id x r, quantumDoubleKLatticeGauge u ρ v = ρ v := by
  have hout (v : TV) : v ∉ torusBox id x r ↔ ¬ (IsNear r (v.1 - x.1) ∧ IsNear r (v.2 - x.2)) :=
    not_congr mem_torusBox
  have hr (v : TV) (hv : v ∉ torusBox id x r) :
      quantumDoubleKRowTransport τ v = quantumDoubleKRowTransport σ v := by
    rw [quantumDoubleKRowTransport, quantumDoubleKRowTransport, h v hv]
  have hc (v : TV) (hv : v ∉ torusBox id x r) (hv' : (v.1, v.2 + 1) ∉ torusBox id x r) :
      quantumDoubleKColTransport τ v = quantumDoubleKColTransport σ v := by
    rw [quantumDoubleKColTransport, quantumDoubleKColTransport, h v hv, h _ hv']
  have hsucc {t c : ZMod height} (h1 : IsNear r (t + 1 - c)) : IsNear (r + 1) (t - c) := by
    have h2 := h1.add isNear_neg_one
    rwa [show t + 1 - c + -1 = t - c by ring] at h2
  have hmono (v : TV) (hv : ¬ (IsNear (r + 1) (v.1 - x.1) ∧ IsNear (r + 1) (v.2 - x.2))) :
      v ∉ torusBox id x r := (hout v).mpr fun h => hv ⟨h.1.mono r.le_succ, h.2.mono r.le_succ⟩
  obtain ⟨g, hg1, hg⟩ := ManyBody.exists_gauge_eq_one_of_isFlatAt (x := x) (r := r + 1)
    (by omega) (by omega) (a := quantumDoubleKRowTransport σ) (b := quantumDoubleKColTransport σ)
    (a' := quantumDoubleKRowTransport τ) (b' := quantumDoubleKColTransport τ)
    (fun y hy => ⟨hr y (hmono y hy), hc y (hmono y hy) ((hout _).mpr fun h1 =>
      hy ⟨h1.1.mono r.le_succ, hsucc h1.2⟩)⟩)
    fun p h1 h2 h3 h4 => ⟨isFlatAt_of_mem_regionFlat hB hσ h1 h2 h3 h4,
      isFlatAt_of_mem_regionFlat hB hτ h1 h2 h3 h4⟩
  -- the transformation is trivial at the left bonds of all blocks outside the box
  have hg2 (v : TV) (hv : v ∉ torusBox id x r) : g v = 1 := by
    have hrow (w : TV) (hw : w ∉ torusBox id x r) : g w = 1 ↔ g (w.1 + 1, w.2) = 1 := by
      have h1 := (hg w).1
      rw [hr w hw, eq_mul_inv_iff_mul_eq] at h1
      constructor <;> intro h2 <;> rw [h2] at h1
      · rw [mul_one] at h1; exact mul_eq_right.mp h1.symm
      · rw [one_mul] at h1; exact mul_eq_left.mp h1
    have hcol (w : TV) (hw : w ∉ torusBox id x r) (hw' : (w.1, w.2 + 1) ∉ torusBox id x r) :
        g w = 1 ↔ g (w.1, w.2 + 1) = 1 := by
      have h1 := (hg w).2
      rw [hc w hw hw', eq_mul_inv_iff_mul_eq] at h1
      constructor <;> intro h2 <;> rw [h2] at h1
      · rw [mul_one] at h1; exact mul_eq_right.mp h1.symm
      · rw [one_mul] at h1; exact mul_eq_left.mp h1
    rcases not_and_or.mp ((hout v).mp hv) with h1 | h1
    · rcases not_isNear_add_or_sub hw h1 with h2 | h2
      · exact (hrow v hv).mpr (hg1 _ fun h3 => h2 (by simpa [sub_add_eq_add_sub] using h3.1))
      · have h3 : ¬ (IsNear (r + 1) (v.1 - 1 - x.1) ∧ IsNear (r + 1) (v.2 - x.2)) :=
          fun h3 => h2 (by rw [sub_right_comm]; exact h3.1)
        have h4 := (hrow (v.1 - 1, v.2) (hmono _ h3)).mp (hg1 _ h3)
        simpa using h4
    · rcases not_isNear_add_or_sub hh h1 with h2 | h2
      · have h3 : ¬ (IsNear (r + 1) (v.1 - x.1) ∧ IsNear (r + 1) (v.2 + 1 - x.2)) :=
          fun h3 => h2 (by rw [sub_add_eq_add_sub]; exact h3.2)
        exact (hcol v hv (hmono _ h3)).mpr (hg1 _ h3)
      · have h3 : ¬ (IsNear (r + 1) (v.1 - x.1) ∧ IsNear (r + 1) (v.2 - 1 - x.2)) :=
          fun h3 => h2 (by rw [sub_right_comm]; exact h3.2)
        have h4 := (hcol (v.1, v.2 - 1) (hmono _ h3) (by simpa using hv)).mp (hg1 _ h3)
        simpa using h4
  -- so the colors of all bonds at such blocks are trivial
  have hu (v : TV) (hv : v ∉ torusBox id x r) (e : E) (he : v ∈ quantumDoubleKBondSupport e) :
      bondColors σ τ g e = 1 := by
    rcases mem_bondSupport_iff.mp he with rfl | rfl | rfl | rfl
    · rw [bondColors_up, hg2 v hv, h v hv]; group
    · rw [bondColors_right]
      have h1 := (hg v).1
      rw [hr v hv, hg2 v hv, inv_one, mul_one] at h1
      exact mul_eq_right.mp h1.symm
    · rw [bondColors_down (hg _).2, hg2 v hv, h v hv]; group
    · rw [bondColors_left, hg2 v hv]
  have hfix (ρ : QuantumDoubleKLatticeConfig width height G) (v : TV)
      (hv : v ∉ torusBox id x r) :
      quantumDoubleKLatticeGauge (bondColors σ τ g) ρ v = ρ v := by
    have h1 := fun e he => hu v hv e (mem_bondSupport_iff.mpr he)
    simp only [quantumDoubleKLatticeGauge]
    rw [h1 (torusUpEdge v) (by simp), h1 (torusRightEdge v) (by simp),
      h1 (torusDownEdge v) (by simp), h1 (torusLeftEdge v) (by simp)]
    simp
  have hB' : torusBox id x r ⊆ B := (ManyBody.torusBox_mono _ x (by omega)).trans hB
  refine ⟨bondColors σ τ g, fun e he => ?_, funext fun v => ?_, hfix⟩
  · obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp he
    exact hu v (fun h => hv' (hB' h)) e hv
  · by_cases hv : v ∈ torusBox id x r
    · exact latticeGauge_bondColors (hσ.1 v (hB' hv)) (hτ.1 v (hB' hv)) (hg v).1 (hg _).2
    · rw [hfix σ v hv, h v hv]

/-- **Flat configurations are locally equivalent.** For two configurations that are flat in a region
containing the box of radius `r + 2`, a change of the colors of the bonds in the region carries the
first to a configuration that agrees with the second on the box of radius `r`. -/
private theorem exists_regionGauge_eqOn {B : Finset TV} {x : TV} {r : ℕ} (hw : 2 * r + 6 ≤ width)
    (hh : 2 * r + 6 ≤ height) (hB : torusBox id x (r + 2) ⊆ B)
    {σ τ : QuantumDoubleKLatticeConfig width height G} (hσ : σ ∈ regionFlat G B)
    (hτ : τ ∈ regionFlat G B) :
    ∃ u ∈ regionGauge G B, ∀ v ∈ torusBox id x r, quantumDoubleKLatticeGauge u σ v = τ v := by
  classical
  obtain ⟨g, hg1, hg2⟩ := ManyBody.exists_gauge_of_isFlatAt (x := x) (r := r + 2)
    (by omega) (by omega) (a := quantumDoubleKRowTransport σ) (b := quantumDoubleKColTransport σ)
    (a' := quantumDoubleKRowTransport τ) (b' := quantumDoubleKColTransport τ)
    fun p h1 h2 h3 h4 => ⟨isFlatAt_of_mem_regionFlat hB hσ h1 h2 h3 h4,
      isFlatAt_of_mem_regionFlat hB hτ h1 h2 h3 h4⟩
  refine ⟨fun e => if ∃ v ∈ torusBox id x r, v ∈ quantumDoubleKBondSupport e then
    bondColors σ τ g e else 1, fun e he => ite_eq_right ?_, fun v hv => ?_⟩
  · rintro ⟨v, hv, hve⟩
    refine he fun w hwe => hB (mem_torusBox.mpr ?_)
    have h1 := isNear_of_mem_bondSupport hve hwe
    have h2 := mem_torusBox.mp hv
    exact ⟨by simpa using (h2.1.add h1.1).mono (by omega),
      by simpa using (h2.2.add h1.2).mono (by omega)⟩
  · have h2 := mem_torusBox.mp hv
    have h1 : quantumDoubleKLatticeGauge (bondColors σ τ g) σ v = τ v := by
      have hvB := hB (ManyBody.torusBox_mono _ x (by omega) hv)
      refine latticeGauge_bondColors (hσ.1 v hvB) (hτ.1 v hvB)
        (hg1 v (h2.1.mono (by omega)) ?_ (h2.2.mono (by omega)))
        (hg2 (v.1, v.2 - 1) (h2.1.mono (by omega)) ?_ ?_)
      · have h3 := (h2.1.add ManyBody.isNear_one).mono (by omega : r + 1 ≤ r + 2)
        rwa [id, sub_add_eq_add_sub] at h3
      · have h3 := (h2.2.add isNear_neg_one).mono (by omega : r + 1 ≤ r + 2)
        rwa [id, ← sub_eq_add_neg, sub_right_comm] at h3
      · simpa using h2.2.mono (by omega : r ≤ r + 2)
    rw [← h1]
    have h3 (e : E) (he : v ∈ quantumDoubleKBondSupport e) :
        ∃ v ∈ torusBox id x r, v ∈ quantumDoubleKBondSupport e := ⟨v, hv, he⟩
    simp only [quantumDoubleKLatticeGauge]
    rw [ite_eq_left (h3 (torusUpEdge v) (mem_bondSupport_iff.mpr (by simp))),
      ite_eq_left (h3 (torusRightEdge v) (mem_bondSupport_iff.mpr (by simp))),
      ite_eq_left (h3 (torusDownEdge v) (mem_bondSupport_iff.mpr (by simp))),
      ite_eq_left (h3 (torusLeftEdge v) (mem_bondSupport_iff.mpr (by simp)))]

/-! ### Local topological quantum order -/

section Finite

variable [Fintype G] [DecidableEq G]

/-- **Local topological quantum order of the quantum double models.** Let `2 r + 6` be at most both
periods of the torus, and let `B` be a region that contains the box of radius `r + 2` about `x`. The
compression of an operator on the box of radius `r` about `x` to the ground space of `B` is a
multiple of the identity. This is the error-correcting property of the quantum double models, Cui et
al., arXiv:1908.02829, for the blocked model of SCP10, arXiv:1001.3807v3, Eq. 7.10. -/
theorem exists_compression_quantumDoubleKInteraction {B : Finset TV} {x : TV} {r : ℕ}
    (hw : 2 * r + 6 ≤ width) (hh : 2 * r + 6 ≤ height) (hB : torusBox id x (r + 2) ⊆ B)
    {O : Matrix (QuantumDoubleKLatticeConfig width height G)
      (QuantumDoubleKLatticeConfig width height G) ℂ}
    (hO : O ∈ supportedOperators (fun _ : TV => G × G × G × G) (torusBox id x r)) :
    ∃ z : ℂ, (quantumDoubleKInteraction G width height).regionGroundProjection B * O *
      (quantumDoubleKInteraction G width height).regionGroundProjection B =
        z • (quantumDoubleKInteraction G width height).regionGroundProjection B := by
  refine ManyBody.exists_compression_eq_smul_of_gauge
    (γ := (quantumDoubleKLatticeGaugePermutation (G := G)).comp (regionGauge G B).subtype)
    (F := regionFlat G B) (fun u σ => latticeGauge_mem_regionFlat_iff B u.val σ) ?_ ?_ ?_
    (ManyBody.Interaction.isStarProjection_regionGroundProjection _ B) (fun ψ hψ => ?_) hO
  · intro u σ τ v _ hv
    change quantumDoubleKLatticeGauge u.val σ v = quantumDoubleKLatticeGauge u.val τ v
    simp only [quantumDoubleKLatticeGauge, hv]
  · intro σ hσ τ hτ h
    obtain ⟨u, hu, h1, h2⟩ := exists_regionGauge_eq (by omega) (by omega) hB hσ hτ h
    exact ⟨⟨u, hu⟩, h1, h2⟩
  · intro σ hσ τ hτ
    obtain ⟨u, hu, h1⟩ := exists_regionGauge_eqOn hw hh hB hσ hτ
    exact ⟨⟨u, hu⟩, h1⟩
  · rw [ManyBody.Interaction.regionGroundProjection_mulVec_eq_self_iff
      quantumDoubleKInteraction_posSemidef] at hψ
    refine ⟨fun σ hσ => ?_, fun u σ => ?_⟩
    · simp only [regionFlat, Set.mem_ofPred_eq, not_and_or, not_forall] at hσ
      obtain ⟨v, hv, h1⟩ | ⟨v, hv, h1⟩ := hσ
      · exact (quantumDoubleKLatticeLocalTerm_mulVec_eq_zero_iff v ψ).mp
          (hψ (.inl v) (Finset.singleton_subset_iff.mpr hv)) σ h1
      · exact (quantumDoubleKLatticePlaquetteTerm_mulVec_eq_zero_iff v ψ).mp
          (hψ (.inr (.inl v)) hv) σ h1
    · exact latticeGauge_eq_of_forall_bondPermutation
        (S := {e | quantumDoubleKBondSupport e ⊆ B})
        (fun e he => (quantumDoubleKLatticeBondTerm_mulVec_eq_zero_iff e ψ).mp
          (hψ (.inr (.inr e)) he)) u.property σ

/-! ### Locality -/

/-- The sites of a term lie in the box of radius one about each of them. -/
private theorem isNear_of_mem_termSupport {i : QuantumDoubleKTermIndex width height} {v w : TV}
    (hv : v ∈ quantumDoubleKTermSupport i) (hw : w ∈ quantumDoubleKTermSupport i) :
    IsNear 1 (w.1 - v.1) ∧ IsNear 1 (w.2 - v.2) := by
  rcases i with z | z | e
  · obtain rfl := Finset.mem_singleton.mp hv
    obtain rfl := Finset.mem_singleton.mp hw
    simp
  · obtain ⟨h1 | h1, h2 | h2⟩ := (mem_plaquetteRegion_iff z v).mp hv <;>
    obtain ⟨h3 | h3, h4 | h4⟩ := (mem_plaquetteRegion_iff z w).mp hw <;>
    simp [h1, h2, h3, h4, ManyBody.isNear_one, isNear_neg_one]
  · exact isNear_of_mem_bondSupport hv hw

omit [NeZero width] [NeZero height] [Fact (2 < width)] [Fact (2 < height)] in
/-- The boxes about a site of the torus are balls of the box graph. -/
theorem torusBox_id_subset_graphBall [NeZero width] [NeZero height] (x : TV) (r : ℕ) :
    torusBox id x r ⊆ graphBall (torusBoxGraph (id : TV → TV)) x r := by
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_torusBox.mp hy
    have h0 {n : ℕ} {t : ZMod n} (h : IsNear 0 t) : t = 0 := by
      obtain ⟨m, h1, h2, rfl⟩ := h.exists_intCast
      obtain rfl : m = 0 := by omega
      simp
    obtain rfl : y = x := Prod.ext (sub_eq_zero.mp (h0 h1)) (sub_eq_zero.mp (h0 h2))
    simp [ManyBody.mem_graphBall]
  · exact ManyBody.torusBox_subset_graphBall (π := (id : TV → TV)) Function.surjective_id x hr

private theorem card_filter_termSupport_le (x : TV) :
    (Finset.univ.filter fun i : QuantumDoubleKTermIndex width height =>
      x ∈ quantumDoubleKTermSupport i).card ≤ 36 := by
  -- a term is determined by its type and its base point, which is one of its sites
  let k : TV ⊕ TV ⊕ TV ⊕ TV → Fin 4 × TV :=
    Sum.elim (fun v => (0, v)) (Sum.elim (fun v => (1, v))
      (Sum.elim (fun v => (2, v)) fun v => (3, v)))
  have hk : Function.Injective k := by
    rintro (v | v | v | v) (w | w | w | w) h <;> simp_all [k]
  let f : QuantumDoubleKTermIndex width height → Fin 4 × TV :=
    k ∘ Sum.map id (Sum.map id torusEdgeEquiv.symm)
  have hf : Function.Injective f := hk.comp (Function.injective_id.sumMap
    (Function.injective_id.sumMap torusEdgeEquiv.symm.injective))
  have hmem (i : QuantumDoubleKTermIndex width height) :
      (f i).2 ∈ quantumDoubleKTermSupport i := by
    rcases i with v | v | e
    · exact Finset.mem_singleton_self v
    · exact (mem_plaquetteRegion_iff v v).mpr (by simp)
    · obtain ⟨v | v, rfl⟩ := torusEdgeEquiv.surjective e
      · simp only [f, k, Function.comp_apply, Sum.map_inr, Equiv.symm_apply_apply, Sum.elim_inr,
          Sum.elim_inl]
        exact (bondSupport_right v).ge (by simp)
      · simp only [f, k, Function.comp_apply, Sum.map_inr, Equiv.symm_apply_apply, Sum.elim_inr]
        exact (bondSupport_up v).ge (by simp)
  calc _ ≤ ((Finset.univ : Finset (Fin 4)) ×ˢ torusBox (id : TV → TV) x 1).card := by
        refine Finset.card_le_card_of_injOn f (fun i hi => ?_) hf.injOn
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
          mem_torusBox.mpr (isNear_of_mem_termSupport (Finset.mem_filter.mp hi).2 (hmem i))⟩)
    _ ≤ 36 := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        have := ManyBody.card_torusBox_le (π := (id : TV → TV)) Function.injective_id x 1
        omega

open scoped Matrix.Norms.L2Operator in
/-- **The quantum double models on all tori are local with the same constants**, which do not depend
on the group. The sites are the blocks, and the graph is that of the boxes. -/
theorem isUniformlyLocal_quantumDoubleKInteraction {K : ℝ} (hK : 4 ≤ K) :
    ManyBody.IsUniformlyLocal (torusBoxGraph (id : TV → TV))
      (quantumDoubleKInteraction G width height) 1 9 36 K 2 where
  nonempty i := by
    rcases i with v | v | e
    · exact Finset.singleton_nonempty v
    · exact ⟨v, (mem_plaquetteRegion_iff v v).mpr (by simp)⟩
    · exact Finset.insert_nonempty _ _
  edist_le i v hv w hw := ManyBody.mem_graphBall.mp
    (torusBox_id_subset_graphBall v 1 (mem_torusBox.mpr (isNear_of_mem_termSupport hv hw)))
  card_le i := by
    obtain ⟨v, hv⟩ : (quantumDoubleKTermSupport i).Nonempty := by
      rcases i with v | v | e
      · exact Finset.singleton_nonempty v
      · exact ⟨v, (mem_plaquetteRegion_iff v v).mpr (by simp)⟩
      · exact Finset.insert_nonempty _ _
    exact (Finset.card_le_card fun w hw => mem_torusBox.mpr (isNear_of_mem_termSupport hv hw)).trans
      (ManyBody.card_torusBox_le (π := (id : TV → TV)) Function.injective_id v 1)
  sum_norm_le x := by
    calc _ ≤ ∑ i with x ∈ quantumDoubleKTermSupport i, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (quantumDoubleKInteraction_isStarProjection i).norm_le
      _ ≤ 36 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_filter_termSupport_le x
  card_sphere_le x d := by
    have h1 : (Finset.univ.filter fun y => (torusBoxGraph (id : TV → TV)).edist x y = d).card ≤
        (2 * d + 1) ^ 2 :=
      (Finset.card_le_card fun y hy => ManyBody.graphBall_torusBoxGraph_subset x d
        (ManyBody.mem_graphBall.mpr (Finset.mem_filter.mp hy).2.le)).trans
        (ManyBody.card_torusBox_le (π := (id : TV → TV)) Function.injective_id x d)
    calc _ ≤ (((2 * d + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ 4 * ((d : ℝ) + 1) ^ 2 := by push_cast; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      _ ≤ _ := by gcongr

end Finite

end TNLean.PEPS
