/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.Cluster.HoneycombPlaquettePartition
public import TNLean.PEPS.FundamentalTheorem.Injective.GaugeAction
import TNLean.PEPS.FundamentalTheorem.ConnectedGraph.InjectiveFundamentalTheorem

/-!
# Plaquette-blocked honeycomb cluster PEPS and its fundamental theorem

Blocking the brick-wall honeycomb cluster PEPS (`honeycombClusterPEPS (6 * m) (2 * n)`) over the
`2 * m * n` hexagonal plaquettes of `HoneycombPlaquettePartition` contracts the six internal bonds
of each plaquette and leaves six crossing bonds of bond dimension two, one to each neighbouring
plaquette.

For `2 ≤ m` and `3 ≤ n` (so `width = 6 * m ≥ 12` and `height = 2 * n ≥ 6`), the six neighbouring
plaquettes of every cell are pairwise distinct and distinct from the cell itself. Thus the
plaquette-blocked network is a genuine PEPS on a connected six-regular triangular-torus simple
graph `honeycombPlaquetteGraph m n` with vertex set `TorusVertex (2 * m) n`, physical dimension
`64 = 2 ^ 6`, and bond dimension `2`:

1. **`honeycombPlaquetteGraph_connected`:** the quotient triangular torus is connected.
2. **`stateCoeff_honeycombPlaquettePEPS`:** contracting `honeycombPlaquettePEPS m n` recovers the
   exact state coefficients of `honeycombClusterPEPS (6 * m) (2 * n)` under grouping each
   plaquette's six qubits into `Fin 64`.
3. **`isInjective_honeycombPlaquettePEPS`:** `honeycombPlaquettePEPS m n` is vertex-injective with
   positive bond dimensions (`Tensor.IsInjective`), repairing the non-injectivity of the unblocked
   and two-site-blocked honeycomb cluster PEPS (`not_isVertexInjective_honeycombClusterPEPS`).
4. **`fundamentalTheorem_honeycombPlaquettePEPS`:** direct instantiation of the injective PEPS
   Fundamental Theorem (`fundamentalTheorem_PEPS`, arXiv:1804.04964, Theorem 2): any injective PEPS
   on `honeycombPlaquetteGraph m n` generating the same state is gauge-equivalent to
   `honeycombPlaquettePEPS m n`.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*, Section IV, lines 1445--1452
- [arXiv:1804.04964](https://arxiv.org/abs/1804.04964) -- A. Molnár, J. Garre-Rubio,
  D. Pérez-García, N. Schuch, J. I. Cirac, *Normal projected entangled pair states generating the
  same state*, Section 3, Theorem 2
- `docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex`
-/

@[expose] public section

open ManyBody (Edge IsRegionBoundaryEdge IsRegionIncidentEdge isRegionBoundaryEdge_touches)
open scoped BigOperators

namespace TNLean.PEPS

section PlaquetteGraph

variable (m n : ℕ) [NeZero m] [NeZero n]

/-- The six neighbouring plaquettes of cell `c = (a, b)` on the `(2 * m) × n` quotient torus,
ordered to match the six exterior bonds `0, ..., 5` of `honeycombFaceExterior`. -/
def honeycombPlaquetteNeighbor (c : TorusVertex (2 * m) n) (i : Fin 6) : TorusVertex (2 * m) n :=
  let s : ZMod n := if c.1.val % 2 = 0 then 0 else 1
  match i with
  | 0 => (c.1 - 1, c.2 + s - 1)
  | 1 => (c.1, c.2 - 1)
  | 2 => (c.1 + 1, c.2 + s - 1)
  | 3 => (c.1 + 1, c.2 + s)
  | 4 => (c.1, c.2 + 1)
  | 5 => (c.1 - 1, c.2 + s)

private lemma zmod_two_mul_add_one_mod_two (a : ZMod (2 * m)) :
    (a + 1).val % 2 = 1 - a.val % 2 := by
  have hdvd : 2 ∣ 2 * m := ⟨m, rfl⟩
  have hlt : 1 < 2 * m := by have := NeZero.pos m; omega
  have : Fact (1 < 2 * m) := ⟨hlt⟩
  rw [ZMod.val_add, ZMod.val_one, Nat.mod_mod_of_dvd _ hdvd]
  omega

private lemma zmod_two_mul_sub_one_mod_two (a : ZMod (2 * m)) :
    (a - 1).val % 2 = 1 - a.val % 2 := by
  have h := zmod_two_mul_add_one_mod_two m (a - 1)
  rw [sub_add_cancel] at h
  omega

private lemma fin6_add_three_cases (i : Fin 6) :
    (i = 0 ∧ i + 3 = 3) ∨ (i = 1 ∧ i + 3 = 4) ∨ (i = 2 ∧ i + 3 = 5) ∨
      (i = 3 ∧ i + 3 = 0) ∨ (i = 4 ∧ i + 3 = 1) ∨ (i = 5 ∧ i + 3 = 2) := by
  fin_cases i <;> decide

omit [NeZero n] in
/-- Crossing the `i`-th boundary of cell `c` and then the opposite `(i + 3)`-th boundary returns
to `c`. -/
theorem honeycombPlaquetteNeighbor_inv (c : TorusVertex (2 * m) n) (i : Fin 6) :
    honeycombPlaquetteNeighbor m n (honeycombPlaquetteNeighbor m n c i) (i + 3) = c := by
  have hadd := zmod_two_mul_add_one_mod_two m c.1
  have hsub := zmod_two_mul_sub_one_mod_two m c.1
  have hmod : c.1.val % 2 = 0 ∨ c.1.val % 2 = 1 := by omega
  rcases fin6_add_three_cases i with
    ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩
  all_goals
    rw [h3]
    rcases hmod with hp | hp
    all_goals
      simp only [honeycombPlaquetteNeighbor, hadd, hsub, hp,
        Nat.sub_zero, Nat.sub_self, one_ne_zero, ↓reduceIte]
      ext <;> ring

omit [NeZero m] [NeZero n] in
/-- For `2 ≤ m` and `3 ≤ n`, no plaquette is its own neighbour. -/
theorem honeycombPlaquetteNeighbor_ne_self (hm : 2 ≤ m) (hn : 3 ≤ n)
    (c : TorusVertex (2 * m) n) (i : Fin 6) :
    honeycombPlaquetteNeighbor m n c i ≠ c := by
  have hx1 : (1 : ZMod (2 * m)) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt (N := 2 * m) (k := 1) (by omega) (by omega)
  have hy1 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt (N := n) (k := 1) (by omega) (by omega)
  intro h
  fin_cases i <;> simp only [honeycombPlaquetteNeighbor, Prod.ext_iff] at h
  · exact hx1 (by linear_combination -h.1)
  · exact hy1 (by linear_combination -h.2)
  · exact hx1 (by linear_combination h.1)
  · exact hx1 (by linear_combination h.1)
  · exact hy1 (by linear_combination h.2)
  · exact hx1 (by linear_combination -h.1)

omit [NeZero m] [NeZero n] in
/-- For `2 ≤ m` and `3 ≤ n`, the six neighbouring plaquettes of `c` are pairwise distinct. -/
theorem honeycombPlaquetteNeighbor_injective (hm : 2 ≤ m) (hn : 3 ≤ n)
    (c : TorusVertex (2 * m) n) :
    Function.Injective (honeycombPlaquetteNeighbor m n c) := by
  have hx1 : (1 : ZMod (2 * m)) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt (N := 2 * m) (k := 1) (by omega) (by omega)
  have hx2 : (2 : ZMod (2 * m)) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt (N := 2 * m) (k := 2) (by omega) (by omega)
  have hy1 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt (N := n) (k := 1) (by omega) (by omega)
  have hy2 : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt (N := n) (k := 2) (by omega) (by omega)
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp only [honeycombPlaquetteNeighbor, Prod.mk.injEq] at h <;> try rfl
  all_goals
    rcases h with ⟨h1, h2⟩
    first
    | exact absurd (by linear_combination h1) hx1
    | exact absurd (by linear_combination -h1) hx1
    | exact absurd (by linear_combination h1) hx2
    | exact absurd (by linear_combination -h1) hx2
    | exact absurd (by linear_combination h2) hy1
    | exact absurd (by linear_combination -h2) hy1
    | exact absurd (by linear_combination h2) hy2
    | exact absurd (by linear_combination -h2) hy2

/-- The quotient triangular-torus simple graph on the `2 * m * n` hexagonal plaquettes for
`2 ≤ m` and `3 ≤ n`. Two plaquettes are adjacent when they share one crossing honeycomb bond. -/
def honeycombPlaquetteGraph (hm : 2 ≤ m) (hn : 3 ≤ n) :
    SimpleGraph (TorusVertex (2 * m) n) where
  Adj c d := ∃ i : Fin 6, d = honeycombPlaquetteNeighbor m n c i
  symm := ⟨by
    rintro c d ⟨i, rfl⟩
    exact ⟨i + 3, (honeycombPlaquetteNeighbor_inv m n c i).symm⟩⟩
  loopless := ⟨by
    rintro c ⟨i, hi⟩
    exact honeycombPlaquetteNeighbor_ne_self m n hm hn c i hi.symm⟩

instance (hm : 2 ≤ m) (hn : 3 ≤ n) : DecidableRel (honeycombPlaquetteGraph m n hm hn).Adj :=
  fun c d => (inferInstance : Decidable (∃ i : Fin 6, d = honeycombPlaquetteNeighbor m n c i))

/-- The quotient triangular-torus plaquette graph is connected. -/
theorem honeycombPlaquetteGraph_connected (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (honeycombPlaquetteGraph m n hm hn).Connected := by
  refine ⟨fun c d => ?_⟩
  have hstepY : ∀ (x : ZMod (2 * m)) (y : ZMod n) (k : ℕ),
      (honeycombPlaquetteGraph m n hm hn).Reachable (x, y) (x, y + (k : ZMod n)) := by
    intro x y k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ⟨4, ?_⟩)
      simp only [honeycombPlaquetteNeighbor]
      ext
      · rfl
      · push_cast; ring
  have hcol : ∀ (x : ZMod (2 * m)) (y₁ y₂ : ZMod n),
      (honeycombPlaquetteGraph m n hm hn).Reachable (x, y₁) (x, y₂) := by
    intro x y₁ y₂
    have h := hstepY x y₁ (y₂ - y₁).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h
  have hstepX : ∀ (k : ℕ) (x : ZMod (2 * m)),
      ∃ y : ZMod n,
        (honeycombPlaquetteGraph m n hm hn).Reachable (x, 0) (x + (k : ZMod (2 * m)), y) := by
    intro k
    induction k with
    | zero => intro x; exact ⟨0, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      refine ⟨y + (if (x + (k : ZMod (2 * m))).val % 2 = 0 then 0 else 1),
        hy.trans (SimpleGraph.Adj.reachable ⟨3, ?_⟩)⟩
      simp only [honeycombPlaquetteNeighbor]
      ext
      · push_cast; ring
      · rfl
  obtain ⟨y, hy⟩ := hstepX (d.1 - c.1).val c.1
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at hy
  exact (hcol c.1 c.2 0).trans (hy.trans (hcol d.1 y d.2))

end PlaquetteGraph

section BlockedPEPS

variable {m n : ℕ} [NeZero m] [NeZero n] [Fact (1 < 6 * m)] [Fact (1 < 2 * n)]

private lemma cast_zmod_mul_add_one {M k N : ℕ} [NeZero N] (hM : M = k * N) (a : ZMod N) :
    ((k * (a + 1).val : ℕ) : ZMod M) = ((k * a.val : ℕ) : ZMod M) + k := by
  subst hM
  have hN : 0 < N := NeZero.pos N
  by_cases hN1 : N = 1
  · subst hN1
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    have hk : (k : ZMod (k * 1)) = 0 := by simpa using (ZMod.natCast_self (k * 1))
    simp [hk]
  · have : Fact (1 < N) := ⟨by omega⟩
    rw [ZMod.val_add, ZMod.val_one]
    by_cases h : a.val + 1 < N
    · rw [Nat.mod_eq_of_lt h]; push_cast; ring
    · have ha : a.val = N - 1 := by have := a.val_lt; omega
      have hmod : (a.val + 1) % N = 0 := by
        rw [ha, show N - 1 + 1 = N by omega, Nat.mod_self]
      rw [hmod, mul_zero, Nat.cast_zero, ha]
      have heq : ((k * (N - 1) : ℕ) : ZMod (k * N)) + k = ((k * N : ℕ) : ZMod (k * N)) := by
        have hkN : k * (N - 1) + k = k * N := by
          calc k * (N - 1) + k = k * (N - 1 + 1) := by ring
            _ = k * N := by rw [Nat.sub_add_cancel hN]
        rw [← hkN]; push_cast; ring
      rw [heq, ZMod.natCast_self]

private lemma cast_zmod_mul_sub_one {M k N : ℕ} [NeZero N] (hM : M = k * N) (a : ZMod N) :
    ((k * (a - 1).val : ℕ) : ZMod M) = ((k * a.val : ℕ) : ZMod M) - k := by
  have h := cast_zmod_mul_add_one hM (a - 1)
  rw [sub_add_cancel] at h
  linear_combination -h

/-- The `i`-th exterior neighbour of plaquette `c` is the `(i + 3)`-th vertex of its `i`-th
neighbouring plaquette. -/
theorem honeycombPlaquette_exterior_eq (c : TorusVertex (2 * m) n) (i : Fin 6) :
    honeycombFaceExterior (6 * m) (2 * n) (honeycombPlaquetteAnchor m n c) i =
      honeycombPlaquetteSite m n (honeycombPlaquetteNeighbor m n c i, i + 3) := by
  have haddX := cast_zmod_mul_add_one (M := 6 * m) (k := 3) (N := 2 * m) (by ring) c.1
  have hsubX := cast_zmod_mul_sub_one (M := 6 * m) (k := 3) (N := 2 * m) (by ring) c.1
  have haddY := cast_zmod_mul_add_one (M := 2 * n) (k := 2) (N := n) rfl c.2
  have hsubY := cast_zmod_mul_sub_one (M := 2 * n) (k := 2) (N := n) rfl c.2
  have hpAdd := zmod_two_mul_add_one_mod_two m c.1
  have hpSub := zmod_two_mul_sub_one_mod_two m c.1
  have hmod : c.1.val % 2 = 0 ∨ c.1.val % 2 = 1 := by omega
  rcases fin6_add_three_cases i with
    ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩
  all_goals
    rw [h3]
    rcases hmod with hp | hp
    all_goals
      simp only [honeycombPlaquetteSite, honeycombPlaquetteNeighbor, honeycombPlaquetteAnchor,
        honeycombFaceExterior, honeycombFaceVertex, hp, hpAdd, hpSub,
        Nat.sub_zero, Nat.sub_self, one_ne_zero, ↓reduceIte, add_zero, add_sub_cancel_right]
      rw [Prod.mk.injEq]
      constructor
      · first | ring1 | (rw [haddX]; ring1) | (rw [hsubX]; ring1)
      · first
          | (simp only [Nat.cast_add, Nat.cast_one, haddY, hsubY]; done)
          | (simp only [Nat.cast_add, Nat.cast_one, haddY, hsubY]; ring1)

/-- The `HexFace` structure for plaquette cell `c` on the `(6 * m) × (2 * n)` torus. -/
def honeycombPlaquetteFace (hm : 2 ≤ m) (hn : 3 ≤ n) (c : TorusVertex (2 * m) n) :
    HexFace (honeycombGraph (6 * m) (2 * n)) :=
  @honeycombFace (6 * m) (2 * n) _ _ _ _ ⟨⟨3 * m, by omega⟩⟩ ⟨⟨n, by omega⟩⟩
    (by omega) (by omega) (honeycombPlaquetteAnchor m n c)
    (honeycombUp_honeycombPlaquetteAnchor (by omega) (by omega) c)

@[simp] theorem honeycombPlaquetteFace_vertex (hm : 2 ≤ m) (hn : 3 ≤ n)
    (c : TorusVertex (2 * m) n) (i : Fin 6) :
    (honeycombPlaquetteFace hm hn c).vertex i = honeycombPlaquetteSite m n (c, i) := rfl

@[simp] theorem honeycombPlaquetteFace_exterior (hm : 2 ≤ m) (hn : 3 ≤ n)
    (c : TorusVertex (2 * m) n) (i : Fin 6) :
    (honeycombPlaquetteFace hm hn c).exterior i =
      honeycombFaceExterior (6 * m) (2 * n) (honeycombPlaquetteAnchor m n c) i := rfl

@[simp] theorem honeycombPlaquetteFace_region (hm : 2 ≤ m) (hn : 3 ≤ n)
    (c : TorusVertex (2 * m) n) :
    (honeycombPlaquetteFace hm hn c).region = honeycombPlaquetteRegion m n c := rfl

/-- The `i`-th crossing boundary edge of plaquette `c` equals the `(i + 3)`-th crossing boundary
edge of its `i`-th neighbouring plaquette. -/
theorem honeycombPlaquetteFace_outer_symm (hm : 2 ≤ m) (hn : 3 ≤ n)
    (c : TorusVertex (2 * m) n) (i : Fin 6) :
    (honeycombPlaquetteFace hm hn c).outer i =
      (honeycombPlaquetteFace hm hn (honeycombPlaquetteNeighbor m n c i)).outer (i + 3) := by
  have hv : (honeycombPlaquetteFace hm hn c).vertex i =
      (honeycombPlaquetteFace hm hn (honeycombPlaquetteNeighbor m n c i)).exterior (i + 3) := by
    simp only [honeycombPlaquetteFace_vertex, honeycombPlaquetteFace_exterior]
    rw [honeycombPlaquette_exterior_eq, honeycombPlaquetteNeighbor_inv]
    have h6 : (i + 3 + 3 : Fin 6) = i := by fin_cases i <;> decide
    rw [h6]
  have he : (honeycombPlaquetteFace hm hn c).exterior i =
      (honeycombPlaquetteFace hm hn (honeycombPlaquetteNeighbor m n c i)).vertex (i + 3) := by
    simp only [honeycombPlaquetteFace_vertex, honeycombPlaquetteFace_exterior]
    exact honeycombPlaquette_exterior_eq c i
  rcases (honeycombPlaquetteFace hm hn (honeycombPlaquetteNeighbor m n c i)).outer_endpoints
      (i + 3) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ManyBody.Edge.ofAdj_eq_of_endpoints _ _ (Or.inr ⟨hv.trans h2.symm, he.trans h1.symm⟩)
  · exact ManyBody.Edge.ofAdj_eq_of_endpoints _ _ (Or.inl ⟨hv.trans h1.symm, he.trans h2.symm⟩)

/-- The unique direction `i : Fin 6` in which an incident edge of `honeycombPlaquetteGraph`
leaves plaquette `c`. -/
noncomputable def plaquetteIncidentDir (hm : 2 ≤ m) (hn : 3 ≤ n) {c : TorusVertex (2 * m) n}
    (ie : IncidentEdge (honeycombPlaquetteGraph m n hm hn) c) : Fin 6 :=
  (IncidentEdge.adj_other (honeycombPlaquetteGraph m n hm hn) ie).choose

omit [Fact (1 < 6 * m)] [Fact (1 < 2 * n)] in
theorem plaquetteNeighbor_incidentDir (hm : 2 ≤ m) (hn : 3 ≤ n) {c : TorusVertex (2 * m) n}
    (ie : IncidentEdge (honeycombPlaquetteGraph m n hm hn) c) :
    honeycombPlaquetteNeighbor m n c (plaquetteIncidentDir hm hn ie) = ie.other :=
  (IncidentEdge.adj_other (honeycombPlaquetteGraph m n hm hn) ie).choose_spec.symm

/-- Bijection between `Fin 6` and the incident edges of plaquette `c` in
`honeycombPlaquetteGraph`. -/
noncomputable def plaquetteIncidentDirEquiv (hm : 2 ≤ m) (hn : 3 ≤ n)
    (c : TorusVertex (2 * m) n) :
    IncidentEdge (honeycombPlaquetteGraph m n hm hn) c ≃ Fin 6 where
  toFun := plaquetteIncidentDir hm hn
  invFun i :=
    ⟨ManyBody.Edge.ofAdj (⟨i, rfl⟩ :
        (honeycombPlaquetteGraph m n hm hn).Adj c (honeycombPlaquetteNeighbor m n c i)), by
      rcases ManyBody.Edge.ofAdj_endpoints (G := honeycombPlaquetteGraph m n hm hn)
        (⟨i, rfl⟩ : (honeycombPlaquetteGraph m n hm hn).Adj c
          (honeycombPlaquetteNeighbor m n c i)) with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2⟩
  left_inv ie := by
    apply Subtype.ext
    have hadj_i : (honeycombPlaquetteGraph m n hm hn).Adj c
        (honeycombPlaquetteNeighbor m n c (plaquetteIncidentDir hm hn ie)) :=
      ⟨plaquetteIncidentDir hm hn ie, rfl⟩
    refine ManyBody.Edge.ofAdj_eq_of_endpoints hadj_i ie.val ?_
    have hoth := plaquetteNeighbor_incidentDir hm hn ie
    rcases ie with ⟨⟨⟨a, b⟩, hab, hadj⟩, hc⟩
    unfold IncidentEdge.other at hoth
    dsimp only at hoth ⊢
    split_ifs at hoth with h
    · exact Or.inl ⟨h.symm, hoth⟩
    · rcases hc with hc | hc
      · exact absurd hc h
      · exact Or.inr ⟨hc.symm, hoth⟩
  right_inv i := by
    apply honeycombPlaquetteNeighbor_injective m n hm hn c
    rw [plaquetteNeighbor_incidentDir]
    have hadj : (honeycombPlaquetteGraph m n hm hn).Adj c (honeycombPlaquetteNeighbor m n c i) :=
      ⟨i, rfl⟩
    change IncidentEdge.other (honeycombPlaquetteGraph m n hm hn)
      ⟨ManyBody.Edge.ofAdj hadj, _⟩ = honeycombPlaquetteNeighbor m n c i
    unfold IncidentEdge.other
    rcases ManyBody.Edge.ofAdj_endpoints hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · have hne : honeycombPlaquetteNeighbor m n c i ≠ c :=
        honeycombPlaquetteNeighbor_ne_self m n hm hn c i
      simp [h1, hne]

/-- Bijection between the incident edges of plaquette `c` in `honeycombPlaquetteGraph` and the
six crossing boundary edges of `honeycombPlaquetteRegion m n c` in the original honeycomb graph. -/
noncomputable def plaquetteIncidentToBoundaryEquiv (hm : 2 ≤ m) (hn : 3 ≤ n)
    (c : TorusVertex (2 * m) n) :
    IncidentEdge (honeycombPlaquetteGraph m n hm hn) c ≃
      {e : Edge (honeycombGraph (6 * m) (2 * n)) //
        IsRegionBoundaryEdge (honeycombPlaquetteRegion m n c) e} :=
  (plaquetteIncidentDirEquiv hm hn c).trans (honeycombPlaquetteFace hm hn c).boundaryEquiv

/-- Map each edge of the quotient plaquette graph to the unique honeycomb bond crossing between
its two endpoint plaquettes. -/
noncomputable def interPlaquetteEdge (hm : 2 ≤ m) (hn : 3 ≤ n)
    (e : Edge (honeycombPlaquetteGraph m n hm hn)) : Edge (honeycombGraph (6 * m) (2 * n)) :=
  (honeycombPlaquetteFace hm hn e.val.1).outer e.property.2.choose

theorem interPlaquetteEdge_eq_outer_of_incident (hm : 2 ≤ m) (hn : 3 ≤ n)
    {c : TorusVertex (2 * m) n}
    (ie : IncidentEdge (honeycombPlaquetteGraph m n hm hn) c) :
    interPlaquetteEdge hm hn ie.val =
      (honeycombPlaquetteFace hm hn c).outer (plaquetteIncidentDir hm hn ie) := by
  have hoth := plaquetteNeighbor_incidentDir hm hn ie
  rcases ie with ⟨e, hc⟩
  rcases e with ⟨⟨a, b⟩, hab, hadj⟩
  unfold interPlaquetteEdge
  dsimp only at hc hoth ⊢
  rcases hc with rfl | rfl
  · have hb : honeycombPlaquetteNeighbor m n a hadj.choose = b := hadj.choose_spec.symm
    have hdir : plaquetteIncidentDir hm hn ⟨⟨(a, b), hab, hadj⟩, Or.inl rfl⟩ = hadj.choose := by
      apply honeycombPlaquetteNeighbor_injective m n hm hn a
      rw [plaquetteNeighbor_incidentDir]
      simp [IncidentEdge.other, hb]
    rw [hdir]
  · set j := hadj.choose
    have hb : b = honeycombPlaquetteNeighbor m n a j := hadj.choose_spec
    have hdir : plaquetteIncidentDir hm hn ⟨⟨(a, b), hab, hadj⟩, Or.inr rfl⟩ = j + 3 := by
      apply honeycombPlaquetteNeighbor_injective m n hm hn b
      rw [plaquetteNeighbor_incidentDir]
      have hoth' : IncidentEdge.other (honeycombPlaquetteGraph m n hm hn)
          ⟨⟨(a, b), hab, hadj⟩, Or.inr rfl⟩ = a := by
        simp [IncidentEdge.other, hab.ne]
      rw [hoth', hb, honeycombPlaquetteNeighbor_inv]
    rw [hdir]
    have hsym := honeycombPlaquetteFace_outer_symm hm hn a j
    simpa [hb] using hsym

private theorem cell_of_mem_plaquetteFace (hm : 2 ≤ m) (hn : 3 ≤ n)
    (c : TorusVertex (2 * m) n) (v : TorusVertex (6 * m) (2 * n))
    (hv : v ∈ (honeycombPlaquetteFace hm hn c).region) :
    ((honeycombPlaquetteSiteEquiv (m := m) (n := n) (by omega) (by omega)).symm v).1 = c := by
  obtain ⟨i, rfl⟩ := ((honeycombPlaquetteFace hm hn c).mem_region_iff v).1 hv
  change ((honeycombPlaquetteSiteEquiv (m := m) (n := n) (by omega) (by omega)).symm
    (honeycombPlaquetteSiteEquiv (m := m) (n := n) (by omega) (by omega) (c, i))).1 = c
  rw [Equiv.symm_apply_apply]

private theorem interPlaquetteEdge_cells (hm : 2 ≤ m) (hn : 3 ≤ n)
    (e : Edge (honeycombPlaquetteGraph m n hm hn)) :
    let siteEquiv := honeycombPlaquetteSiteEquiv (m := m) (n := n) (by omega) (by omega)
    ((siteEquiv.symm (interPlaquetteEdge hm hn e).val.1).1 = e.val.1 ∧
      (siteEquiv.symm (interPlaquetteEdge hm hn e).val.2).1 = e.val.2) ∨
    ((siteEquiv.symm (interPlaquetteEdge hm hn e).val.1).1 = e.val.2 ∧
      (siteEquiv.symm (interPlaquetteEdge hm hn e).val.2).1 = e.val.1) := by
  let siteEquiv := honeycombPlaquetteSiteEquiv (m := m) (n := n) (by omega) (by omega)
  dsimp only [interPlaquetteEdge]
  set j := e.property.2.choose
  have h1 := (honeycombPlaquetteFace hm hn e.val.1).outer_endpoints j
  have hext : (honeycombPlaquetteFace hm hn e.val.1).exterior j = siteEquiv (e.val.2, j + 3) := by
    rw [honeycombPlaquetteFace_exterior, honeycombPlaquette_exterior_eq]
    have hb : e.val.2 = honeycombPlaquetteNeighbor m n e.val.1 j := e.property.2.choose_spec
    rw [← hb]
    rfl
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine Or.inl ⟨?_, ?_⟩
    · exact cell_of_mem_plaquetteFace hm hn e.val.1 _
        (ha ▸ (honeycombPlaquetteFace hm hn e.val.1).vertex_mem_region j)
    · rw [hb, hext, Equiv.symm_apply_apply]
  · refine Or.inr ⟨?_, ?_⟩
    · rw [ha, hext, Equiv.symm_apply_apply]
    · exact cell_of_mem_plaquetteFace hm hn e.val.1 _
        (hb ▸ (honeycombPlaquetteFace hm hn e.val.1).vertex_mem_region j)

private theorem inner_ne_interPlaquetteEdge (hm : 2 ≤ m) (hn : 3 ≤ n)
    (c : TorusVertex (2 * m) n) (i : Fin 6)
    (e : Edge (honeycombPlaquetteGraph m n hm hn)) :
    (honeycombPlaquetteFace hm hn c).inner i ≠ interPlaquetteEdge hm hn e := by
  intro h
  have h1 := cell_of_mem_plaquetteFace hm hn c _
    ((honeycombPlaquetteFace hm hn c).inner_mem_region i).1
  have h2 := cell_of_mem_plaquetteFace hm hn c _
    ((honeycombPlaquetteFace hm hn c).inner_mem_region i).2
  rw [h] at h1 h2
  rcases interPlaquetteEdge_cells hm hn e with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact e.property.1.ne ((ha.symm.trans h1).trans (h2.symm.trans hb))
  · exact e.property.1.ne ((hb.symm.trans h2).trans (h1.symm.trans ha))

/-- Global decomposition of the edges of `honeycombGraph (6 * m) (2 * n)` into internal plaquette
bonds `(c, i)` and inter-plaquette edges `Edge (honeycombPlaquetteGraph m n hm hn)`. -/
noncomputable def honeycombEdgeEquiv (hm : 2 ≤ m) (hn : 3 ≤ n) :
    ((TorusVertex (2 * m) n × Fin 6) ⊕ Edge (honeycombPlaquetteGraph m n hm hn)) ≃
      Edge (honeycombGraph (6 * m) (2 * n)) :=
  Equiv.ofBijective
    (fun
      | .inl (c, i) => (honeycombPlaquetteFace hm hn c).inner i
      | .inr e => interPlaquetteEdge hm hn e)
    ⟨by
      rintro (⟨c₁, i₁⟩ | e₁) (⟨c₂, i₂⟩ | e₂) h
      all_goals dsimp only at h
      · have hc : c₁ = c₂ := by
          have h1 := cell_of_mem_plaquetteFace hm hn c₁ _
            ((honeycombPlaquetteFace hm hn c₁).inner_mem_region i₁).1
          have h2 := cell_of_mem_plaquetteFace hm hn c₂ _
            ((honeycombPlaquetteFace hm hn c₂).inner_mem_region i₂).1
          rw [h] at h1
          exact h1.symm.trans h2
        subst hc
        exact congrArg (fun j => Sum.inl (c₁, j))
          ((honeycombPlaquetteFace hm hn c₁).inner_injective h)
      · exact (inner_ne_interPlaquetteEdge hm hn c₁ i₁ e₂ h).elim
      · exact (inner_ne_interPlaquetteEdge hm hn c₂ i₂ e₁ h.symm).elim
      · have hcells : (e₁.val.1 = e₂.val.1 ∧ e₁.val.2 = e₂.val.2) ∨
            (e₁.val.1 = e₂.val.2 ∧ e₁.val.2 = e₂.val.1) := by
          rcases interPlaquetteEdge_cells hm hn e₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
            rcases interPlaquetteEdge_cells hm hn e₂ with ⟨a2, b2⟩ | ⟨a2, b2⟩
          · rw [h] at a1 b1; exact Or.inl ⟨a1.symm.trans a2, b1.symm.trans b2⟩
          · rw [h] at a1 b1; exact Or.inr ⟨a1.symm.trans a2, b1.symm.trans b2⟩
          · rw [h] at a1 b1; exact Or.inr ⟨b1.symm.trans b2, a1.symm.trans a2⟩
          · rw [h] at a1 b1; exact Or.inl ⟨b1.symm.trans b2, a1.symm.trans a2⟩
        rcases hcells with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact congrArg Sum.inr (Subtype.ext (Prod.ext h1 h2))
        · exfalso
          have hlt1 := e₁.property.1
          have hlt2 := e₂.property.1
          rw [h1, h2] at hlt1
          exact lt_asymm hlt1 hlt2, by
      intro g
      let siteEquiv := honeycombPlaquetteSiteEquiv (m := m) (n := n) (by omega) (by omega)
      set p₁ := siteEquiv.symm g.val.1
      set p₂ := siteEquiv.symm g.val.2
      have hg1 : g.val.1 ∈ (honeycombPlaquetteFace hm hn p₁.1).region := by
        rw [(honeycombPlaquetteFace hm hn p₁.1).mem_region_iff]
        exact ⟨p₁.2, siteEquiv.apply_symm_apply g.val.1⟩
      by_cases hc : p₁.1 = p₂.1
      · have hg2 : g.val.2 ∈ (honeycombPlaquetteFace hm hn p₁.1).region := by
          rw [(honeycombPlaquetteFace hm hn p₁.1).mem_region_iff]
          refine ⟨p₂.2, ?_⟩
          change siteEquiv (p₁.1, p₂.2) = g.val.2
          rw [hc]
          exact siteEquiv.apply_symm_apply g.val.2
        obtain ⟨i, hi⟩ := (honeycombPlaquetteFace hm hn p₁.1).eq_inner_of_internal g hg1 hg2
        exact ⟨.inl (p₁.1, i), hi⟩
      · have hg2 : g.val.2 ∉ (honeycombPlaquetteFace hm hn p₁.1).region := by
          intro hmem
          exact hc (cell_of_mem_plaquetteFace hm hn p₁.1 g.val.2 hmem).symm
        obtain ⟨i, hi⟩ := (honeycombPlaquetteFace hm hn p₁.1).eq_outer_of_boundary g
          (Or.inl ⟨hg1, hg2⟩)
        let ie := (plaquetteIncidentDirEquiv hm hn p₁.1).symm i
        refine ⟨.inr ie.val, ?_⟩
        change interPlaquetteEdge hm hn ie.val = g
        rw [interPlaquetteEdge_eq_outer_of_incident hm hn ie]
        change (honeycombPlaquetteFace hm hn p₁.1).outer
          ((plaquetteIncidentDirEquiv hm hn p₁.1) ie) = g
        rw [(plaquetteIncidentDirEquiv hm hn p₁.1).apply_symm_apply i, hi]⟩

/-- Canonical encoding between six-qubit configurations `Fin 6 → Fin 2` and `Fin 64`. -/
noncomputable def bits6EquivFin64 : (Fin 6 → Fin 2) ≃ Fin 64 :=
  Fintype.equivFinOfCardEq (by simp)

/-- Unpack a plaquette-blocked physical configuration `TorusVertex (2 * m) n → Fin 64` into a
sitewise spin configuration on `TorusVertex (6 * m) (2 * n)`. -/
noncomputable def unpackPlaquetteSpin (hm : 2 ≤ m) (hn : 3 ≤ n)
    (σ : TorusVertex (2 * m) n → Fin 64) (v : TorusVertex (6 * m) (2 * n)) : Fin 2 :=
  let p := (honeycombPlaquetteSiteEquiv (m := m) (n := n) (by omega) (by omega)).symm v
  bits6EquivFin64.symm (σ p.1) p.2

/-- **The hexagonal-plaquette-blocked honeycomb cluster PEPS** on the connected six-regular
triangular torus `honeycombPlaquetteGraph m n` (`2 ≤ m`, `3 ≤ n`), with physical dimension `64`
and uniform bond dimension `2`. Its vertex tensor at plaquette `c` is the open-region contraction
`openRegionWeight` of `honeycombClusterPEPS (6 * m) (2 * n)` on `honeycombPlaquetteRegion m n c`.

Source: arXiv:2011.12127, Section IV, lines 1445--1452;
`docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex`. -/
noncomputable def honeycombPlaquettePEPS (hm : 2 ≤ m) (hn : 3 ≤ n) :
    Tensor (honeycombPlaquetteGraph m n hm hn) 64 where
  bondDim _ := 2
  component c η s :=
    openRegionWeight (honeycombClusterPEPS (6 * m) (2 * n)) (honeycombPlaquetteRegion m n c)
      (fun b => η ((plaquetteIncidentToBoundaryEquiv hm hn c).symm b))
      (fun w => bits6EquivFin64.symm s ((honeycombPlaquetteFace hm hn c).rowEquiv.symm w))

-- Unification of open-region weights must not unfold their defining sums.
attribute [local irreducible] openRegionWeight

/-- **Exact contraction equality between the plaquette-blocked and honeycomb cluster PEPS.**
Contracting `honeycombPlaquettePEPS` over the quotient triangular torus produces the exact same
amplitudes as contracting `honeycombClusterPEPS` on the `(6 * m) × (2 * n)` brick-wall torus.

Source: arXiv:2011.12127, Section IV, lines 1445--1452;
`docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex`. -/
theorem stateCoeff_honeycombPlaquettePEPS (hm : 2 ≤ m) (hn : 3 ≤ n)
    (σ : TorusVertex (2 * m) n → Fin 64) :
    stateCoeff (honeycombPlaquettePEPS hm hn) σ =
      stateCoeff (honeycombClusterPEPS (6 * m) (2 * n)) (unpackPlaquetteSpin hm hn σ) := by
  classical
  let siteEquiv := honeycombPlaquetteSiteEquiv (m := m) (n := n) (by omega) (by omega)
  let edgeEquiv := honeycombEdgeEquiv hm hn
  let configEquiv :
      VirtualConfig (honeycombClusterPEPS (6 * m) (2 * n)) ≃
        ((c : TorusVertex (2 * m) n) → (Fin 6 → Fin 2)) ×
          VirtualConfig (honeycombPlaquettePEPS hm hn) :=
    ((Equiv.arrowCongr edgeEquiv.symm (Equiv.refl (Fin 2))).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      ((Equiv.curry (TorusVertex (2 * m) n) (Fin 6) (Fin 2)).prodCongr (Equiv.refl _))
  have hcomp_eq : ∀ (c : TorusVertex (2 * m) n)
      (η_ext : VirtualConfig (honeycombPlaquettePEPS hm hn)),
      (honeycombPlaquettePEPS hm hn).component c (fun ie => η_ext ie.val) (σ c) =
        ∑ x : Fin 6 → Fin 2,
          ∏ i : Fin 6,
            (honeycombClusterPEPS (6 * m) (2 * n)).component (siteEquiv (c, i))
              (fun ie =>
                (honeycombPlaquetteFace hm hn c).configEquiv.symm
                  (x, fun j => η_ext ((plaquetteIncidentDirEquiv hm hn c).symm j).val)
                  ⟨ie.val, isRegionIncidentEdge_of_regionVertex _
                    ((honeycombPlaquetteFace hm hn c).rowEquiv i) ie⟩)
              (bits6EquivFin64.symm (σ c) i) := by
    intro c η_ext
    let F := honeycombPlaquetteFace hm hn c
    let bdry : RegionBoundaryConfig (honeycombClusterPEPS (6 * m) (2 * n)) F.region :=
      fun b => η_ext ((plaquetteIncidentToBoundaryEquiv hm hn c).symm b).val
    have hbdry (j : Fin 6) :
        bdry (F.boundaryEquiv j) = η_ext ((plaquetteIncidentDirEquiv hm hn c).symm j).val := by
      change η_ext (((plaquetteIncidentDirEquiv hm hn c).trans F.boundaryEquiv).symm
        (F.boundaryEquiv j)).val = _
      rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    change openRegionWeight (honeycombClusterPEPS (6 * m) (2 * n)) F.region bdry
        (fun w => bits6EquivFin64.symm (σ c) (F.rowEquiv.symm w)) = _
    rw [F.openRegionWeight_eq_sum_internal]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [hbdry]
    unfold regionIncidentWeight
    rw [← F.rowEquiv.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Equiv.symm_apply_apply]
    rfl
  rw [stateCoeff, stateCoeff, ← configEquiv.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun η_ext _ => ?_
  simp_rw [hcomp_eq]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun η_int _ => ?_
  rw [← siteEquiv.prod_comp]
  rw [show (∏ p : TorusVertex (2 * m) n × Fin 6,
      (honeycombClusterPEPS (6 * m) (2 * n)).component (siteEquiv p)
        (fun ie => configEquiv.symm (η_int, η_ext) ie.val)
        (unpackPlaquetteSpin hm hn σ (siteEquiv p))) =
      ∏ c : TorusVertex (2 * m) n, ∏ i : Fin 6,
        (honeycombClusterPEPS (6 * m) (2 * n)).component (siteEquiv (c, i))
          (fun ie => configEquiv.symm (η_int, η_ext) ie.val)
          (unpackPlaquetteSpin hm hn σ (siteEquiv (c, i))) from Fintype.prod_prod_type _]
  refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun i _ => ?_
  have hspin : unpackPlaquetteSpin hm hn σ (siteEquiv (c, i)) = bits6EquivFin64.symm (σ c) i := by
    simp [unpackPlaquetteSpin, siteEquiv]
  rw [hspin]
  congr 1
  funext ie
  let F := honeycombPlaquetteFace hm hn c
  let eInc : {e : Edge (honeycombGraph (6 * m) (2 * n)) // IsRegionIncidentEdge F.region e} :=
    ⟨ie.val, isRegionIncidentEdge_of_regionVertex _ (F.rowEquiv i) ie⟩
  obtain ⟨j | j, hj⟩ := F.incidentEquiv.surjective eInc
  · have hleft : F.configEquiv.symm
        (η_int c, fun k => η_ext ((plaquetteIncidentDirEquiv hm hn c).symm k).val) eInc =
        η_int c j := by
      rw [← hj]
      change Sum.elim (η_int c) _ (F.incidentEquiv.symm (F.incidentEquiv (.inl j))) = η_int c j
      rw [Equiv.symm_apply_apply]; rfl
    have hright : configEquiv.symm (η_int, η_ext) ie.val = η_int c j := by
      have he : ie.val = edgeEquiv (.inl (c, j)) := (congrArg Subtype.val hj).symm
      rw [he]
      change Sum.elim (Function.uncurry η_int) η_ext (edgeEquiv.symm (edgeEquiv (.inl (c, j)))) =
        η_int c j
      rw [Equiv.symm_apply_apply]; rfl
    exact hleft.trans hright.symm
  · have hleft : F.configEquiv.symm
        (η_int c, fun k => η_ext ((plaquetteIncidentDirEquiv hm hn c).symm k).val) eInc =
        η_ext ((plaquetteIncidentDirEquiv hm hn c).symm j).val := by
      rw [← hj]
      change Sum.elim (η_int c) _ (F.incidentEquiv.symm (F.incidentEquiv (.inr j))) = _
      rw [Equiv.symm_apply_apply]; rfl
    have hright : configEquiv.symm (η_int, η_ext) ie.val =
        η_ext ((plaquetteIncidentDirEquiv hm hn c).symm j).val := by
      let ieQ := (plaquetteIncidentDirEquiv hm hn c).symm j
      have he : ie.val = edgeEquiv (.inr ieQ.val) := by
        have h1 : ie.val = F.outer j := (congrArg Subtype.val hj).symm
        have h2 : edgeEquiv (.inr ieQ.val) = F.outer j := by
          change interPlaquetteEdge hm hn ieQ.val = F.outer j
          rw [interPlaquetteEdge_eq_outer_of_incident hm hn ieQ]
          change F.outer ((plaquetteIncidentDirEquiv hm hn c) ieQ) = F.outer j
          simp [ieQ]
        exact h1.trans h2.symm
      rw [he]
      change Sum.elim (Function.uncurry η_int) η_ext (edgeEquiv.symm (edgeEquiv (.inr ieQ.val))) = _
      rw [Equiv.symm_apply_apply]; rfl
    exact hleft.trans hright.symm

/-- **Vertex injectivity and positive bond dimensions of the plaquette-blocked honeycomb PEPS.**
Source: arXiv:2011.12127, Section IV, lines 1445--1452;
`docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex`. -/
theorem isInjective_honeycombPlaquettePEPS (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (honeycombPlaquettePEPS hm hn).IsInjective := by
  refine ⟨fun c => ?_, fun _ => by simp [honeycombPlaquettePEPS]⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let F := honeycombPlaquetteFace hm hn c
  let eB : ((ie : IncidentEdge (honeycombPlaquetteGraph m n hm hn) c) → Fin 2) ≃
      RegionBoundaryConfig (honeycombClusterPEPS (6 * m) (2 * n)) F.region :=
    Equiv.arrowCongr (plaquetteIncidentToBoundaryEquiv hm hn c) (Equiv.refl (Fin 2))
  let g' : RegionBoundaryConfig (honeycombClusterPEPS (6 * m) (2 * n)) F.region → ℂ :=
    fun μ => g (eB.symm μ)
  have hmap : openRegionMap (honeycombClusterPEPS (6 * m) (2 * n)) F.region g' =
      openRegionMap (honeycombClusterPEPS (6 * m) (2 * n)) F.region 0 := by
    funext σ
    rw [map_zero, Pi.zero_apply, openRegionMap_apply]
    let s : Fin 64 := bits6EquivFin64 (fun i => σ (F.rowEquiv i))
    have hgs := congrFun hg s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgs
    rw [← eB.sum_comp]
    refine (Finset.sum_congr rfl fun η _ => ?_).trans hgs
    have hg' : g' (eB η) = g η := by simp [g']
    have hσ : (fun w => bits6EquivFin64.symm s (F.rowEquiv.symm w)) = σ := by
      funext w
      simp [s]
    rw [hg']
    change g η * openRegionWeight (honeycombClusterPEPS (6 * m) (2 * n)) F.region (eB η) σ =
      g η * openRegionWeight (honeycombClusterPEPS (6 * m) (2 * n)) F.region (eB η)
        (fun w => bits6EquivFin64.symm s (F.rowEquiv.symm w))
    rw [hσ]
  have hzero := F.openRegionMap_injective hmap
  intro η
  let η' : IncidentEdge (honeycombPlaquetteGraph m n hm hn) c → Fin 2 := η
  have hη : g' (eB η') = 0 := congrFun hzero (eB η')
  change g (eB.symm (eB η')) = 0 at hη
  rw [Equiv.symm_apply_apply] at hη
  exact hη

/-- **Fundamental theorem of injective PEPS applied to the plaquette-blocked honeycomb cluster
state.** Any injective PEPS on the quotient triangular torus `honeycombPlaquetteGraph m n`
(`2 ≤ m`, `3 ≤ n`) generating the same state as `honeycombPlaquettePEPS hm hn` is related to it
by invertible edge gauge transformations.

Source: arXiv:2011.12127, Section IV, lines 1445--1452; arXiv:1804.04964, Section 3, Theorem 2;
`docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex`. -/
theorem fundamentalTheorem_honeycombPlaquettePEPS (hm : 2 ≤ m) (hn : 3 ≤ n)
    (B : Tensor (honeycombPlaquetteGraph m n hm hn) 64)
    (hB : B.IsInjective)
    (hAB : SameState (honeycombPlaquettePEPS hm hn) B) :
    GaugeEquiv (honeycombPlaquettePEPS hm hn) B :=
  fundamentalTheorem_PEPS (honeycombPlaquettePEPS hm hn) B
    (isInjective_honeycombPlaquettePEPS hm hn) hB hAB
    (honeycombPlaquetteGraph_connected m n hm hn)

end BlockedPEPS

end TNLean.PEPS
