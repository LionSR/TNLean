/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleLatticeHamiltonian
public import TNLean.PEPS.Injectivity.Closure.PairConjugacy
public import TNLean.PEPS.Graph.Holonomy.RegularTorusCompatibility
public import TNLean.PEPS.Graph.Holonomy.TorusParallelSection
import TNLean.PEPS.Injectivity.TorusSector.TorusFlatConnectionGauge

/-!
# Flat holonomy classes and gauge orbits of the torus quantum double

SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2861–2923: on the periodic `w × h`
torus (`3 ≤ w, h`), a locally flat configuration of the clockwise `K`-tensor
obeys all four-block hole-plaquette constraints if and only if its horizontal
and vertical transports form a flat discrete connection. Its two based
non-contractible cycle holonomies commute and define a topological sector in
`CommutingPairConjugacyClass G`.

1. Every coherent bond color change `u : E → G` conjugates both cycle holonomies
   by `u (torusLeftEdge 0)`, preserving the topological sector.
2. Conversely, the bond-gauge group `E → G` acts transitively on every flat
   holonomy sector.
3. Every commuting pair `(g, h)` is realized by an explicit flat witness
   configuration `quantumDoubleKSectorWitness g h`.

**Scope restriction (native simple torus):** Both periods are at least three.
See `docs/paper-gaps/scp10_quantum_double_local_hamiltonian.tex` and
`docs/paper-gaps/rmp_peps_examples_small_torus.tex`.
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local notation "TV" => TorusVertex width height
local notation "E" => Edge (torusGraph width height)

variable {G : Type*} [Group G]

/-- Horizontal transport of a blocked `K`-spin configuration from `v` to `v + (1, 0)`. -/
def quantumDoubleKRowTransport (x : QuantumDoubleKLatticeConfig width height G) (v : TV) : G :=
  (x v).1⁻¹ * (x v).2.2.2⁻¹

/-- Vertical transport of a blocked `K`-spin configuration from `v` to `v + (0, 1)`. -/
def quantumDoubleKColTransport (x : QuantumDoubleKLatticeConfig width height G) (v : TV) : G :=
  (x (v.1, v.2 + 1)).2.2.1⁻¹ * (x v).2.2.2⁻¹

/-- Horizontal non-contractible cycle holonomy along row `y = 0`. -/
def quantumDoubleKHorizHolonomy (x : QuantumDoubleKLatticeConfig width height G) : G :=
  zmodTransport (fun i => quantumDoubleKRowTransport x (i, 0)) width

/-- Vertical non-contractible cycle holonomy along column `x = 0`. -/
def quantumDoubleKVertHolonomy (x : QuantumDoubleKLatticeConfig width height G) : G :=
  zmodTransport (fun j => quantumDoubleKColTransport x (0, j)) height

omit [NeZero width] [NeZero height] [Fact (2 < width)] [Fact (2 < height)] in
/-- On locally flat configurations, plaquette hole flatness is equivalent to
discrete flatness of the horizontal and vertical transports. -/
theorem isQuantumDoubleKFlat_iff_isTorusFlat
    (x : QuantumDoubleKLatticeConfig width height G) :
    IsQuantumDoubleKFlat x ↔
      (∀ v : TV, quantumDoubleKHolonomy (x v) = 1) ∧
        IsTorusFlat (quantumDoubleKRowTransport x) (quantumDoubleKColTransport x) := by
  have hb_of_loc {s : G × G × G × G} (hloc : quantumDoubleKHolonomy s = 1) :
      s.1⁻¹ * s.2.2.2⁻¹ * s.2.2.1⁻¹ = s.2.1 := by
    simp only [quantumDoubleKHolonomy] at hloc
    have h1 : s.2.1 * (s.2.2.1 * s.2.2.2) = s.1⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      simpa [mul_assoc] using hloc
    calc
      s.1⁻¹ * s.2.2.2⁻¹ * s.2.2.1⁻¹
          = s.2.1 * (s.2.2.1 * s.2.2.2) * s.2.2.2⁻¹ * s.2.2.1⁻¹ := by rw [← h1]
      _ = s.2.1 := by group
  constructor <;> rintro ⟨hloc, hflat⟩ <;> refine ⟨hloc, fun v => ?_⟩
  · have hb := hb_of_loc (hloc (v.1, v.2 + 1))
    have hp := hflat v
    simp only [quantumDoubleKLatticePlaquetteHolonomy] at hp
    simp only [quantumDoubleKRowTransport, quantumDoubleKColTransport]
    have hplaq : (x (v.1 + 1, v.2 + 1)).2.2.1⁻¹ * (x (v.1 + 1, v.2)).2.2.2⁻¹ *
        (x v).1⁻¹ = (x (v.1, v.2 + 1)).2.1 := by
      apply eq_of_mul_inv_eq_one
      have := congrArg Inv.inv hp
      simp only [inv_one, mul_inv_rev] at this
      simpa [mul_assoc] using this
    calc
      (x (v.1 + 1, v.2 + 1)).2.2.1⁻¹ * (x (v.1 + 1, v.2)).2.2.2⁻¹ *
          ((x v).1⁻¹ * (x v).2.2.2⁻¹)
          = ((x (v.1 + 1, v.2 + 1)).2.2.1⁻¹ * (x (v.1 + 1, v.2)).2.2.2⁻¹ *
              (x v).1⁻¹) * (x v).2.2.2⁻¹ := by group
      _ = (x (v.1, v.2 + 1)).2.1 * (x v).2.2.2⁻¹ := by rw [hplaq]
      _ = ((x (v.1, v.2 + 1)).1⁻¹ * (x (v.1, v.2 + 1)).2.2.2⁻¹ *
            (x (v.1, v.2 + 1)).2.2.1⁻¹) * (x v).2.2.2⁻¹ := by rw [hb]
      _ = _ := by group
  · have hb := hb_of_loc (hloc (v.1, v.2 + 1))
    have hf := hflat v
    simp only [quantumDoubleKRowTransport, quantumDoubleKColTransport] at hf
    have hcancel : (x (v.1 + 1, v.2 + 1)).2.2.1⁻¹ * (x (v.1 + 1, v.2)).2.2.2⁻¹ *
        (x v).1⁻¹ = (x (v.1, v.2 + 1)).2.1 := by
      apply mul_right_cancel (b := (x v).2.2.2⁻¹)
      calc
        (x (v.1 + 1, v.2 + 1)).2.2.1⁻¹ * (x (v.1 + 1, v.2)).2.2.2⁻¹ *
            (x v).1⁻¹ * (x v).2.2.2⁻¹
            = (x (v.1 + 1, v.2 + 1)).2.2.1⁻¹ * (x (v.1 + 1, v.2)).2.2.2⁻¹ *
                ((x v).1⁻¹ * (x v).2.2.2⁻¹) := by group
        _ = (x (v.1, v.2 + 1)).1⁻¹ * (x (v.1, v.2 + 1)).2.2.2⁻¹ *
              ((x (v.1, v.2 + 1)).2.2.1⁻¹ * (x v).2.2.2⁻¹) := hf
        _ = ((x (v.1, v.2 + 1)).1⁻¹ * (x (v.1, v.2 + 1)).2.2.2⁻¹ *
              (x (v.1, v.2 + 1)).2.2.1⁻¹) * (x v).2.2.2⁻¹ := by group
        _ = (x (v.1, v.2 + 1)).2.1 * (x v).2.2.2⁻¹ := by rw [hb]
    simp only [quantumDoubleKLatticePlaquetteHolonomy]
    rw [← hcancel]
    group

omit [NeZero width] [NeZero height] [Fact (2 < width)] [Fact (2 < height)] in
/-- The two non-contractible holonomies of a flat configuration commute. -/
theorem commute_quantumDoubleKHolonomies {x : QuantumDoubleKLatticeConfig width height G}
    (hx : IsQuantumDoubleKFlat x) :
    Commute (quantumDoubleKVertHolonomy x)⁻¹ (quantumDoubleKHorizHolonomy x) :=
  ((isQuantumDoubleKFlat_iff_isTorusFlat x).mp hx).2.commute_holonomies.symm.inv_left

/-- The topological sector of a flat configuration in `CommutingPairConjugacyClass G`,
recording `(B_x⁻¹, A_x)` modulo simultaneous conjugation. -/
def quantumDoubleKHolonomyClass (x : QuantumDoubleKLatticeConfig width height G)
    (hx : IsQuantumDoubleKFlat x) : CommutingPairConjugacyClass G :=
  ⟨pairConjugacyClass G ((quantumDoubleKVertHolonomy x)⁻¹, quantumDoubleKHorizHolonomy x),
    commute_quantumDoubleKHolonomies hx⟩

theorem quantumDoubleKRowTransport_gauge (u : E → G)
    (x : QuantumDoubleKLatticeConfig width height G) (v : TV) :
    quantumDoubleKRowTransport (quantumDoubleKLatticeGauge u x) v =
      u (torusLeftEdge (v.1 + 1, v.2)) * quantumDoubleKRowTransport x v *
        (u (torusLeftEdge v))⁻¹ := by
  simp [quantumDoubleKRowTransport, quantumDoubleKLatticeGauge, torusLeftEdge,
    mul_inv_rev, mul_assoc]

theorem quantumDoubleKColTransport_gauge (u : E → G)
    (x : QuantumDoubleKLatticeConfig width height G) (v : TV) :
    quantumDoubleKColTransport (quantumDoubleKLatticeGauge u x) v =
      u (torusLeftEdge (v.1, v.2 + 1)) * quantumDoubleKColTransport x v *
        (u (torusLeftEdge v))⁻¹ := by
  simp [quantumDoubleKColTransport, quantumDoubleKLatticeGauge, torusDownEdge,
    mul_inv_rev, mul_assoc]

private theorem zmodTransport_conj {n : ℕ} (c c' k : ZMod n → G)
    (h : ∀ i, c' i = k (i + 1) * c i * (k i)⁻¹) (m : ℕ) :
    zmodTransport c' m = k m * zmodTransport c m * (k 0)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [zmodTransport_succ, zmodTransport_succ, ih, h m, Nat.cast_succ]
    group

theorem quantumDoubleKHorizHolonomy_gauge (u : E → G)
    (x : QuantumDoubleKLatticeConfig width height G) :
    quantumDoubleKHorizHolonomy (quantumDoubleKLatticeGauge u x) =
      u (torusLeftEdge (0 : TV)) * quantumDoubleKHorizHolonomy x *
        (u (torusLeftEdge (0 : TV)))⁻¹ := by
  have h := zmodTransport_conj
    (fun i => quantumDoubleKRowTransport x (i, 0))
    (fun i => quantumDoubleKRowTransport (quantumDoubleKLatticeGauge u x) (i, 0))
    (fun i => u (torusLeftEdge (i, 0)))
    (fun i => quantumDoubleKRowTransport_gauge u x (i, 0)) width
  have h0 : ((0 : ZMod width), (0 : ZMod height)) = (0 : TV) := rfl
  simpa only [quantumDoubleKHorizHolonomy, ZMod.natCast_self, h0] using h

theorem quantumDoubleKVertHolonomy_gauge (u : E → G)
    (x : QuantumDoubleKLatticeConfig width height G) :
    quantumDoubleKVertHolonomy (quantumDoubleKLatticeGauge u x) =
      u (torusLeftEdge (0 : TV)) * quantumDoubleKVertHolonomy x *
        (u (torusLeftEdge (0 : TV)))⁻¹ := by
  have h := zmodTransport_conj
    (fun j => quantumDoubleKColTransport x (0, j))
    (fun j => quantumDoubleKColTransport (quantumDoubleKLatticeGauge u x) (0, j))
    (fun j => u (torusLeftEdge (0, j)))
    (fun j => quantumDoubleKColTransport_gauge u x (0, j)) height
  have h0 : ((0 : ZMod width), (0 : ZMod height)) = (0 : TV) := rfl
  simpa only [quantumDoubleKVertHolonomy, ZMod.natCast_self, h0] using h

/-- Every coherent bond color change preserves the topological holonomy sector. -/
theorem quantumDoubleKHolonomyClass_gauge (u : E → G)
    (x : QuantumDoubleKLatticeConfig width height G) (hx : IsQuantumDoubleKFlat x) :
    quantumDoubleKHolonomyClass (quantumDoubleKLatticeGauge u x)
        ((isQuantumDoubleKFlat_latticeGauge_iff u x).mpr hx) =
      quantumDoubleKHolonomyClass x hx := by
  apply Subtype.ext
  apply (pairConjugacyClass_eq_iff _ _).mpr
  refine ⟨u (torusLeftEdge (0 : TV)), ?_, ?_⟩
  · rw [quantumDoubleKVertHolonomy_gauge]
    group
  · exact quantumDoubleKHorizHolonomy_gauge u x

/-- The bond-gauge group `E → G` acts transitively on every flat holonomy sector.
This is the core orbit classification for nonabelian quantum-double ground states. -/
theorem exists_quantumDoubleKLatticeGauge_eq_of_holonomyClass_eq
    {x x' : QuantumDoubleKLatticeConfig width height G}
    (hx : IsQuantumDoubleKFlat x) (hx' : IsQuantumDoubleKFlat x')
    (heq : quantumDoubleKHolonomyClass x hx = quantumDoubleKHolonomyClass x' hx') :
    ∃ u : E → G, quantumDoubleKLatticeGauge u x = x' := by
  have hclass := congrArg Subtype.val heq
  obtain ⟨q, hBinv, hA⟩ := (pairConjugacyClass_eq_iff _ _).mp hclass.symm
  have hB : quantumDoubleKVertHolonomy x' = q * quantumDoubleKVertHolonomy x * q⁻¹ := by
    have := congrArg Inv.inv hBinv
    simpa [mul_inv_rev, mul_assoc] using this
  have hfx := ((isQuantumDoubleKFlat_iff_isTorusFlat x).mp hx).2
  have hfx' := ((isQuantumDoubleKFlat_iff_isTorusFlat x').mp hx').2
  let τ := torusTreeGauge (quantumDoubleKRowTransport x) (quantumDoubleKColTransport x)
  let τ' := torusTreeGauge (quantumDoubleKRowTransport x') (quantumDoubleKColTransport x')
  let k : TV → G := fun v => τ' v * q * (τ v)⁻¹
  have hk_row (v : TV) :
      k (v.1 + 1, v.2) * quantumDoubleKRowTransport x v * (k v)⁻¹ =
        quantumDoubleKRowTransport x' v := by
    have hmid : (τ (v.1 + 1, v.2))⁻¹ * quantumDoubleKRowTransport x v * τ v =
        if v.1 + 1 = 0 then quantumDoubleKHorizHolonomy x else 1 := hfx.torusTreeGauge_right v
    have hmid' : (τ' (v.1 + 1, v.2))⁻¹ * quantumDoubleKRowTransport x' v * τ' v =
        if v.1 + 1 = 0 then quantumDoubleKHorizHolonomy x' else 1 := hfx'.torusTreeGauge_right v
    have hconj : q * (if v.1 + 1 = 0 then quantumDoubleKHorizHolonomy x else 1) * q⁻¹ =
        if v.1 + 1 = 0 then quantumDoubleKHorizHolonomy x' else 1 := by
      split_ifs
      · exact hA.symm
      · simp
    calc
      k (v.1 + 1, v.2) * quantumDoubleKRowTransport x v * (k v)⁻¹
          = τ' (v.1 + 1, v.2) * (q * ((τ (v.1 + 1, v.2))⁻¹ *
              quantumDoubleKRowTransport x v * τ v) * q⁻¹) * (τ' v)⁻¹ := by
                simp only [k]; group
      _ = τ' (v.1 + 1, v.2) * ((τ' (v.1 + 1, v.2))⁻¹ *
            quantumDoubleKRowTransport x' v * τ' v) * (τ' v)⁻¹ := by
              rw [hmid, hconj, ← hmid']
      _ = quantumDoubleKRowTransport x' v := by group
  have hk_col (v : TV) :
      k (v.1, v.2 + 1) * quantumDoubleKColTransport x v * (k v)⁻¹ =
        quantumDoubleKColTransport x' v := by
    have hmid : (τ (v.1, v.2 + 1))⁻¹ * quantumDoubleKColTransport x v * τ v =
        if v.2 + 1 = 0 then quantumDoubleKVertHolonomy x else 1 := hfx.torusTreeGauge_up v
    have hmid' : (τ' (v.1, v.2 + 1))⁻¹ * quantumDoubleKColTransport x' v * τ' v =
        if v.2 + 1 = 0 then quantumDoubleKVertHolonomy x' else 1 := hfx'.torusTreeGauge_up v
    have hconj : q * (if v.2 + 1 = 0 then quantumDoubleKVertHolonomy x else 1) * q⁻¹ =
        if v.2 + 1 = 0 then quantumDoubleKVertHolonomy x' else 1 := by
      split_ifs
      · exact hB.symm
      · simp
    calc
      k (v.1, v.2 + 1) * quantumDoubleKColTransport x v * (k v)⁻¹
          = τ' (v.1, v.2 + 1) * (q * ((τ (v.1, v.2 + 1))⁻¹ *
              quantumDoubleKColTransport x v * τ v) * q⁻¹) * (τ' v)⁻¹ := by
                simp only [k]; group
      _ = τ' (v.1, v.2 + 1) * ((τ' (v.1, v.2 + 1))⁻¹ *
            quantumDoubleKColTransport x' v * τ' v) * (τ' v)⁻¹ := by
              rw [hmid, hconj, ← hmid']
      _ = quantumDoubleKColTransport x' v := by group
  let u : E → G := fun e =>
    Sum.elim (fun v => k (v.1 + 1, v.2))
      (fun v => (x' v).2.2.2⁻¹ * k v * (x v).2.2.2) (torusEdgeEquiv.symm e)
  have huR (v : TV) : u (torusRightEdge v) = k (v.1 + 1, v.2) := by
    change Sum.elim _ _ (torusEdgeEquiv.symm (torusEdgeEquiv (Sum.inl v))) = _
    simp
  have huL (v : TV) : u (torusLeftEdge v) = k v := by
    rw [torusLeftEdge, huR]
    simp
  have huU (v : TV) : u (torusUpEdge v) = (x' v).2.2.2⁻¹ * k v * (x v).2.2.2 := by
    change Sum.elim _ _ (torusEdgeEquiv.symm (torusEdgeEquiv (Sum.inr v))) = _
    simp
  refine ⟨u, funext fun v => ?_⟩
  have h4 : (quantumDoubleKLatticeGauge u x v).2.2.2 = (x' v).2.2.2 := by
    simp only [quantumDoubleKLatticeGauge, huL, huU]
    group
  have h1 : (quantumDoubleKLatticeGauge u x v).1 = (x' v).1 := by
    have hrow := hk_row v
    simp only [quantumDoubleKRowTransport] at hrow
    have hinv := congrArg Inv.inv hrow
    simp only [mul_inv_rev, inv_inv, mul_assoc] at hinv
    simp only [quantumDoubleKLatticeGauge, huU, huR]
    calc
      (x' v).2.2.2⁻¹ * k v * (x v).2.2.2 * (x v).1 * (k (v.1 + 1, v.2))⁻¹
          = (x' v).2.2.2⁻¹ * (k v * ((x v).2.2.2 * ((x v).1 * (k (v.1 + 1, v.2))⁻¹))) := by
              group
      _ = (x' v).2.2.2⁻¹ * ((x' v).2.2.2 * (x' v).1) := by rw [hinv]
      _ = (x' v).1 := by group
  have h3 : (quantumDoubleKLatticeGauge u x v).2.2.1 = (x' v).2.2.1 := by
    have hcol := hk_col (v.1, v.2 - 1)
    simp only [quantumDoubleKColTransport, sub_add_cancel] at hcol
    have hinv := congrArg Inv.inv hcol
    simp only [mul_inv_rev, inv_inv, mul_assoc] at hinv
    simp only [quantumDoubleKLatticeGauge, torusDownEdge, huU, huL]
    calc
      (x' (v.1, v.2 - 1)).2.2.2⁻¹ * k (v.1, v.2 - 1) * (x (v.1, v.2 - 1)).2.2.2 *
          (x v).2.2.1 * (k v)⁻¹
          = (x' (v.1, v.2 - 1)).2.2.2⁻¹ * (k (v.1, v.2 - 1) *
              ((x (v.1, v.2 - 1)).2.2.2 * ((x v).2.2.1 * (k v)⁻¹))) := by group
      _ = (x' (v.1, v.2 - 1)).2.2.2⁻¹ * ((x' (v.1, v.2 - 1)).2.2.2 * (x' v).2.2.1) := by
            rw [hinv]
      _ = (x' v).2.2.1 := by group
  have h2 : (quantumDoubleKLatticeGauge u x v).2.1 = (x' v).2.1 := by
    have hhol1 := (quantumDoubleKHolonomy_latticeGauge_eq_one_iff u x v).mpr (hx.1 v)
    have hhol2 := hx'.1 v
    simp only [quantumDoubleKHolonomy, h1, h3, h4] at hhol1 hhol2
    have hmul : (x' v).1 * (quantumDoubleKLatticeGauge u x v).2.1 *
        ((x' v).2.2.1 * (x' v).2.2.2) =
        (x' v).1 * (x' v).2.1 * ((x' v).2.2.1 * (x' v).2.2.2) := by
      rw [← mul_assoc, ← mul_assoc, hhol1, hhol2]
    exact mul_left_cancel (mul_right_cancel hmul)
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-! ### Explicit flat witness for every commuting pair -/

/-- Explicit flat spin configuration on the torus with horizontal holonomy `h`
and vertical holonomy `g⁻¹`, built from a commuting pair `(g, h)`. -/
def quantumDoubleKSectorWitness (g h : G) : QuantumDoubleKLatticeConfig width height G :=
  fun v => quantumDoubleKSpins
    (1, torusHorizontalClosureElement h v,
      torusVerticalClosureElement g (v.1, v.2 - 1), 1)

private theorem zmodTransport_seam {n : ℕ} [NeZero n] (a : G) :
    zmodTransport (fun i : ZMod n => if i + 1 = 0 then a else 1) n = a := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  subst hm
  have hlt (k : ℕ) (hk : k < m + 1) :
      zmodTransport (fun i : ZMod (m + 1) => if i + 1 = 0 then a else 1) k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [zmodTransport_succ, ih (by omega), mul_one]
      have hne : ((k : ZMod (m + 1)) + 1) ≠ 0 := by
        intro hz
        have hv := congrArg ZMod.val hz
        rw [← Nat.cast_succ, ZMod.val_natCast_of_lt hk, ZMod.val_zero] at hv
        omega
      simp [hne]
  rw [zmodTransport_succ, hlt m (by omega), mul_one]
  have heq : ((m : ZMod (m + 1)) + 1) = 0 := by
    rw [← Nat.cast_succ, ZMod.natCast_self]
  simp [heq]

omit [NeZero width] [NeZero height] [Fact (2 < width)] [Fact (2 < height)] in
theorem quantumDoubleKRowTransport_sectorWitness (g h : G) (v : TV) :
    quantumDoubleKRowTransport (quantumDoubleKSectorWitness g h) v =
      torusHorizontalClosureElement h v := by
  simp [quantumDoubleKRowTransport, quantumDoubleKSectorWitness, quantumDoubleKSpins]

omit [NeZero width] [NeZero height] [Fact (2 < width)] [Fact (2 < height)] in
theorem quantumDoubleKColTransport_sectorWitness (g h : G) (v : TV) :
    quantumDoubleKColTransport (quantumDoubleKSectorWitness g h) v =
      (torusVerticalClosureElement g v)⁻¹ := by
  simp [quantumDoubleKColTransport, quantumDoubleKSectorWitness, quantumDoubleKSpins]

omit [NeZero height] [Fact (2 < width)] [Fact (2 < height)] in
theorem quantumDoubleKHorizHolonomy_sectorWitness (g h : G) :
    quantumDoubleKHorizHolonomy (width := width) (height := height)
      (quantumDoubleKSectorWitness g h) = h := by
  simp only [quantumDoubleKHorizHolonomy, quantumDoubleKRowTransport_sectorWitness,
    torusHorizontalClosureElement]
  exact zmodTransport_seam h

omit [NeZero width] [Fact (2 < width)] [Fact (2 < height)] in
theorem quantumDoubleKVertHolonomy_sectorWitness (g h : G) :
    quantumDoubleKVertHolonomy (width := width) (height := height)
      (quantumDoubleKSectorWitness g h) = g⁻¹ := by
  simp only [quantumDoubleKVertHolonomy, quantumDoubleKColTransport_sectorWitness,
    torusVerticalClosureElement]
  have hfun : (fun j : ZMod height => (if j + 1 = 0 then g else 1)⁻¹) =
      (fun j : ZMod height => if j + 1 = 0 then g⁻¹ else 1) := by
    funext j; split_ifs <;> simp
  rw [hfun]
  exact zmodTransport_seam g⁻¹

omit [NeZero width] [NeZero height] [Fact (2 < width)] [Fact (2 < height)] in
theorem isQuantumDoubleKFlat_sectorWitness {g h : G} (hgh : Commute g h) :
    IsQuantumDoubleKFlat (width := width) (height := height)
      (quantumDoubleKSectorWitness g h) := by
  rw [isQuantumDoubleKFlat_iff_isTorusFlat]
  refine ⟨fun v => quantumDoubleKHolonomy_spins _, fun v => ?_⟩
  simp only [quantumDoubleKRowTransport_sectorWitness, quantumDoubleKColTransport_sectorWitness,
    torusHorizontalClosureElement, torusVerticalClosureElement]
  split_ifs
  · exact hgh.inv_left.eq
  · simp
  · simp
  · simp

omit [Fact (2 < width)] [Fact (2 < height)] in
theorem quantumDoubleKHolonomyClass_sectorWitness {g h : G} (hgh : Commute g h) :
    quantumDoubleKHolonomyClass (width := width) (height := height)
        (quantumDoubleKSectorWitness g h) (isQuantumDoubleKFlat_sectorWitness hgh) =
      ⟨pairConjugacyClass G (g, h), hgh⟩ := by
  apply Subtype.ext
  simp [quantumDoubleKHolonomyClass, quantumDoubleKHorizHolonomy_sectorWitness,
    quantumDoubleKVertHolonomy_sectorWitness]

end TNLean.PEPS
