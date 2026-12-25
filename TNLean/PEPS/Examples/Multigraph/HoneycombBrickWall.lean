/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.DependentBond.DependentBondNetwork
public import TNLean.PEPS.Examples.Cluster.HoneycombCluster
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The honeycomb brick-wall cluster state on a labelled multigraph

**Source.** Cirac, Pérez-García, Schuch, Verstraete 2021 (arXiv:2011.12127), Section IV,
`Papers/2011.12127/TN-Review-main.tex` line 1445: the cluster state on the honeycomb lattice,
represented as a PEPS with copy tensor $\lvert 0000\rangle+\lvert 1111\rangle$ at every site and
Hadamard matrix $\frac{1}{\sqrt{2}}\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$
on every bond, is the unique ground state of the commuting stabilizer parent Hamiltonian.

**Formalized here.** First, for any finite directed multigraph `(tail, head)`, the network of
vertex copy tensors and bond Hadamard matrices contracts to
$2^{-|E|/2}\prod_{e\in E}(-1)^{\sigma_{\mathrm{tail}(e)}\sigma_{\mathrm{head}(e)}}$
(`multigraphGraphStateCoeff_eq_circuitSign`), with no simple-graph or vertex-ordering assumption.
Second, the brick-wall honeycomb on $\mathbb{Z}_w\times\mathbb{Z}_h$ is formalized as a labelled
multigraph `HoneycombLabelledBond width height` with one horizontal bond anchored at every site
and one vertical bond anchored at every even-parity site (`honeycombUp`). For every positive
`width` and even `height ≥ 2` (including `width = 2` and `height = 2`, resolving the honeycomb
section of `docs/paper-gaps/rmp_peps_examples_small_torus.tex`):

* every site has exactly three incident labelled bond endpoints (`card_honeycombIncidentEndpoint`),
  lying on three pairwise distinct labelled bonds whenever `width ≥ 2`
  (`honeycombIncidentEndpoint_bond_injective`, `card_honeycombIncidentBond`);
* when `width` and `height` are both even, the multigraph is bipartite across `honeycombUp`
  (`honeycombLabelledBond_bipartite`);
* for all `width ≥ 2` and even `height ≥ 2`, the multigraph is loop-free
  (`honeycombLabelledBond_tail_ne_head`), its cluster PEPS is nonzero, satisfies the commuting
  stabilizer equations $K_v\lvert\psi\rangle=\lvert\psi\rangle$, and is the unique ground state
  (up to scale) of the stabilizer parent Hamiltonian $-\sum_v K_v$
  (`honeycombMultigraphHamiltonian_eq_neg_card_smul_iff`);
* for `width ≥ 3` and even `height ≥ 2`, the labelled bonds biject with the simple-graph edges of
  `honeycombGraph width height` (`honeycombLabelledBondEquivEdge`), and the multigraph PEPS and
  stabilizers agree identically with `honeycombClusterPEPS` and `honeycombStabilizer`.

**Local fix (sign of the parent Hamiltonian):** as in
`TNLean/PEPS/Examples/Cluster/HoneycombCluster.lean`, the parent Hamiltonian is
$-\sum_i X_i Z_j Z_k Z_l$ rather than $+\sum_i X_i Z_j Z_k Z_l$. Documented in
`docs/paper-gaps/rmp_honeycomb_cluster_peps.tex`.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*, Section IV, line 1445
-/

@[expose] public section

open scoped BigOperators
open ManyBody (Edge)
open TNLean.Network.DependentBondNetwork

namespace TNLean
namespace PEPS

/-! ### Graph-state PEPS on an arbitrary finite directed multigraph -/

section MultigraphGraphState

variable {Vertex EdgeT : Type*} [Fintype Vertex] [Fintype EdgeT]
  [DecidableEq Vertex] [DecidableEq EdgeT]

open Classical in
/-- The copy tensor $\lvert 0\dots 0\rangle+\lvert 1\dots 1\rangle$ at a vertex of a directed
multigraph: equals `1` when every incident bond endpoint matches the physical bit `s`, and `0`
otherwise. Source: arXiv:2011.12127, Section IV, line 1445. -/
noncomputable def multigraphCopyTensor (tail head : EdgeT → Vertex) (v : Vertex)
    (η : LocalConfig tail head (fun _ => Fin 2) v) (s : Fin 2) : ℂ :=
  if ∀ p, η p = s then 1 else 0

/-- The normalized Hadamard bond matrix
$\frac{1}{\sqrt{2}}\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$.
Source: arXiv:2011.12127, Section IV, line 1445. -/
noncomputable def hadamardMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of hadamardEntry

/-- The contracted graph-state PEPS on a directed multigraph `(tail, head)` with the copy tensor
at every vertex and the normalized Hadamard matrix on every labelled bond.
Source: arXiv:2011.12127, Section IV, line 1445. -/
noncomputable def multigraphGraphStateCoeff (tail head : EdgeT → Vertex) (σ : Vertex → Fin 2) :
    ℂ :=
  network tail head (fun _ => Fin 2) (multigraphCopyTensor tail head) (fun _ => hadamardMatrix) σ

/-- Source: arXiv:2011.12127, Section IV, line 1445.
On any finite directed multigraph, placing the copy tensor at every vertex and the normalized
Hadamard matrix on every bond yields $2^{-|E|/2}\prod_{e\in E}(-1)^{\sigma_{\mathrm{tail}(e)}
\sigma_{\mathrm{head}(e)}}$. -/
theorem multigraphGraphStateCoeff_eq_circuitSign (tail head : EdgeT → Vertex)
    (σ : Vertex → Fin 2) :
    multigraphGraphStateCoeff tail head σ =
      Complex.invSqrtTwo ^ Fintype.card EdgeT * graphCircuitSign tail head σ := by
  classical
  unfold multigraphGraphStateCoeff network
  let β₀ : EndpointConfig (fun _ : EdgeT => Fin 2) := fun p => σ (endpointVertex tail head p)
  rw [Fintype.sum_eq_single β₀]
  · have hsite :
        (∏ v : Vertex, multigraphCopyTensor tail head v (endpointSiteEquiv tail head _ β₀ v)
          (σ v)) = 1 := by
      refine Finset.prod_eq_one fun v _ => ?_
      unfold multigraphCopyTensor
      exact ite_eq_left fun p => by simpa [β₀] using congrArg σ p.property
    rw [hsite, mul_one, bondWeight]
    simp only [β₀, endpointVertex, Bool.false_eq_true, ↓reduceIte, hadamardMatrix, Matrix.of_apply,
      hadamardEntry, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      graphCircuitSign]
    congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [mul_comm]
  · intro β hβ
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hβ
    have hzero :
        (∏ v : Vertex, multigraphCopyTensor tail head v (endpointSiteEquiv tail head _ β v)
          (σ v)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (endpointVertex tail head p)) ?_
      unfold multigraphCopyTensor
      exact ite_eq_right fun hall => hp (hall ⟨p, rfl⟩)
    rw [hzero, mul_zero]

omit [Fintype Vertex] [DecidableEq EdgeT] in
/-- At any vertex with at least two incident labelled bond endpoints, the copy tensor maps a
virtual space of dimension at least `4` into the two-dimensional qubit space and is therefore not
injective. -/
theorem not_linearIndependent_multigraphCopyTensor (tail head : EdgeT → Vertex) (v : Vertex)
    (hv : 2 ≤ Fintype.card (IncidentEndpoint tail head v)) :
    ¬ LinearIndependent ℂ (multigraphCopyTensor tail head v) := by
  classical
  intro h
  have hc := h.fintype_card_le_finrank
  have hcard : Fintype.card (LocalConfig tail head (fun _ => Fin 2) v) =
      2 ^ Fintype.card (IncidentEndpoint tail head v) := by
    simp
  rw [hcard, Module.finrank_fin_fun] at hc
  have : 2 ^ 2 ≤ 2 ^ Fintype.card (IncidentEndpoint tail head v) :=
    Nat.pow_le_pow_right (by norm_num) hv
  omega

end MultigraphGraphState

/-! ### The labelled brick-wall honeycomb multigraph -/

section HoneycombMultigraph

variable (width height : ℕ) [NeZero width] [NeZero height]

/-- Labelled bonds of the brick-wall honeycomb on $\mathbb{Z}_w\times\mathbb{Z}_h$:
`Sum.inl v` is the horizontal bond from `v` to `(v.1 + 1, v.2)`, and `Sum.inr ⟨v, hv⟩` is the
vertical bond from an even-parity site `v` to `(v.1, v.2 + 1)`. Parallel horizontal bonds at
`width = 2` remain distinct. Source: arXiv:2011.12127, Section IV, line 1445. -/
abbrev HoneycombLabelledBond :=
  TorusVertex width height ⊕ {v : TorusVertex width height // honeycombUp width height v}

variable {width height}

/-- The tail vertex of a labelled honeycomb brick-wall bond. -/
def honeycombLabelledBondTail (e : HoneycombLabelledBond width height) :
    TorusVertex width height :=
  match e with
  | Sum.inl v => v
  | Sum.inr v => v.val

/-- The head vertex of a labelled honeycomb brick-wall bond. -/
def honeycombLabelledBondHead (e : HoneycombLabelledBond width height) :
    TorusVertex width height :=
  match e with
  | Sum.inl v => (v.1 + 1, v.2)
  | Sum.inr v => (v.val.1, v.val.2 + 1)

private theorem one_lt_of_neZero_even {n : ℕ} [NeZero n] (h : Even n) : 1 < n := by
  obtain ⟨k, hk⟩ := h
  have hne := NeZero.ne n
  omega

omit [NeZero width] in
private theorem honeycombUp_add_snd [Fact (Even height)] (v : TorusVertex width height) :
    honeycombUp width height (v.1, v.2 + 1) ↔ ¬ honeycombUp width height v := by
  have : Fact (1 < height) := ⟨one_lt_of_neZero_even Fact.out⟩
  have hdvd : 2 ∣ height := even_iff_two_dvd.mp (Fact.out : Even height)
  simp only [honeycombUp, ZMod.val_add, ZMod.val_one]
  have := Nat.mod_mod_of_dvd (v.2.val + 1) hdvd
  generalize (v.2.val + 1) % height = k at *
  omega

omit [NeZero height] in
private theorem honeycombUp_add_fst [Fact (Even width)] (v : TorusVertex width height) :
    honeycombUp width height (v.1 + 1, v.2) ↔ ¬ honeycombUp width height v := by
  have : Fact (1 < width) := ⟨one_lt_of_neZero_even Fact.out⟩
  have hdvd : 2 ∣ width := even_iff_two_dvd.mp (Fact.out : Even width)
  simp only [honeycombUp, ZMod.val_add, ZMod.val_one]
  have := Nat.mod_mod_of_dvd (v.1.val + 1) hdvd
  generalize (v.1.val + 1) % width = k at *
  omega

/-- The vertical neighbour of `v` in the labelled brick-wall honeycomb: above when `x + y` is
even and below when `x + y` is odd. -/
def honeycombBrickVertical (v : TorusVertex width height) : TorusVertex width height :=
  if honeycombUp width height v then (v.1, v.2 + 1) else (v.1, v.2 - 1)

/-- The three incident labelled bond endpoints at a site `v` of the brick-wall honeycomb for any
positive `width` and even `height ≥ 2`: `0` is the right horizontal bond, `1` is the left
horizontal bond, and `2` is the unique vertical bond. -/
def honeycombIncidentEndpoint [Fact (Even height)] (v : TorusVertex width height) (k : Fin 3) :
    IncidentEndpoint (honeycombLabelledBondTail (width := width) (height := height))
      honeycombLabelledBondHead v :=
  match k with
  | ⟨0, _⟩ => ⟨(Sum.inl v, false), rfl⟩
  | ⟨1, _⟩ => ⟨(Sum.inl (v.1 - 1, v.2), true), by
      simp [endpointVertex, honeycombLabelledBondHead]⟩
  | ⟨2, _⟩ =>
      if hv : honeycombUp width height v then
        ⟨(Sum.inr ⟨v, hv⟩, false), rfl⟩
      else
        ⟨(Sum.inr ⟨(v.1, v.2 - 1), by
            by_contra hu
            have h := (honeycombUp_add_snd (width := width) (height := height) (v.1, v.2 - 1)).mpr
              hu
            simp only [sub_add_cancel] at h
            exact hv h⟩, true), by
          simp [endpointVertex, honeycombLabelledBondHead]⟩

/-- Every site of the brick-wall honeycomb multigraph has its incident labelled bond endpoints in
bijection with `Fin 3`, for all positive `width` and even `height ≥ 2` (including `width = 2` and
`height = 2`). -/
def honeycombIncidentEndpointEquiv [Fact (Even height)] (v : TorusVertex width height) :
    IncidentEndpoint (honeycombLabelledBondTail (width := width) (height := height))
      honeycombLabelledBondHead v ≃ Fin 3 where
  toFun p :=
    match p.val with
    | (Sum.inl _, false) => 0
    | (Sum.inl _, true) => 1
    | (Sum.inr _, _) => 2
  invFun := honeycombIncidentEndpoint v
  left_inv p := by
    rcases p with ⟨⟨e | ⟨u, hu⟩, b⟩, hp⟩
    · cases b
      · simp only [endpointVertex, Bool.false_eq_true, ↓reduceIte,
          honeycombLabelledBondTail] at hp
        subst hp
        rfl
      · simp only [endpointVertex, ↓reduceIte, honeycombLabelledBondHead] at hp
        apply Subtype.ext
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hp
        have he : e = (v.1 - 1, v.2) := Prod.ext (eq_sub_of_add_eq h1) h2
        subst he
        rfl
    · cases b
      · simp only [endpointVertex, Bool.false_eq_true, ↓reduceIte,
          honeycombLabelledBondTail] at hp
        subst hp
        apply Subtype.ext
        simp [honeycombIncidentEndpoint, hu]
      · simp only [endpointVertex, ↓reduceIte, honeycombLabelledBondHead] at hp
        have hnot : ¬ honeycombUp width height v := by
          rw [← hp]
          exact fun h => (honeycombUp_add_snd u).mp h hu
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hp
        have hu' : u = (v.1, v.2 - 1) := Prod.ext h1 (eq_sub_of_add_eq h2)
        apply Subtype.ext
        simp [honeycombIncidentEndpoint, hnot, hu']
  right_inv k := by
    fin_cases k
    · rfl
    · rfl
    · dsimp only [honeycombIncidentEndpoint]
      split_ifs <;> rfl

/-- Source: arXiv:2011.12127, Section IV, line 1445.
For every positive `width` and even `height ≥ 2`, every site of the brick-wall honeycomb
multigraph has exactly three incident labelled bond endpoints. -/
theorem card_honeycombIncidentEndpoint [Fact (Even height)] (v : TorusVertex width height) :
    Fintype.card (IncidentEndpoint (honeycombLabelledBondTail (width := width) (height := height))
      honeycombLabelledBondHead v) = 3 := by
  rw [Fintype.card_congr (honeycombIncidentEndpointEquiv v), Fintype.card_fin]

omit [NeZero width] in
/-- Source: arXiv:2011.12127, Section IV, line 1445.
For every `width ≥ 2` and even `height ≥ 2`, the three incident labelled bond endpoints at a site
`v` of the brick-wall honeycomb multigraph lie on three pairwise distinct bonds. -/
theorem honeycombIncidentEndpoint_bond_injective [Fact (1 < width)] [Fact (Even height)]
    (v : TorusVertex width height) :
    Function.Injective (fun k : Fin 3 =>
      (honeycombIncidentEndpoint (width := width) (height := height) v k).val.1) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> dsimp only [honeycombIncidentEndpoint] at h
  · rfl
  · exfalso
    have h1 : v.1 = v.1 - 1 := congrArg Prod.fst (Sum.inl.inj h)
    exact (one_ne_zero : (1 : ZMod width) ≠ 0) (sub_eq_self.mp h1.symm)
  · split_ifs at h
  · exfalso
    have h1 : v.1 - 1 = v.1 := congrArg Prod.fst (Sum.inl.inj h)
    exact (one_ne_zero : (1 : ZMod width) ≠ 0) (sub_eq_self.mp h1)
  · rfl
  · split_ifs at h
  · split_ifs at h
  · split_ifs at h
  · rfl

/-- Source: arXiv:2011.12127, Section IV, line 1445.
For every `width ≥ 2` and even `height ≥ 2`, every site `v` of the brick-wall honeycomb multigraph
is incident to exactly three distinct labelled bonds. -/
theorem card_honeycombIncidentBond [Fact (1 < width)] [Fact (Even height)]
    (v : TorusVertex width height) :
    Fintype.card {e : HoneycombLabelledBond width height //
      honeycombLabelledBondTail e = v ∨ honeycombLabelledBondHead e = v} = 3 := by
  classical
  let f : Fin 3 → {e : HoneycombLabelledBond width height //
      honeycombLabelledBondTail e = v ∨ honeycombLabelledBondHead e = v} := fun k =>
    ⟨(honeycombIncidentEndpoint (width := width) (height := height) v k).val.1, by
      have hp := (honeycombIncidentEndpoint (width := width) (height := height) v k).property
      cases hb : (honeycombIncidentEndpoint (width := width) (height := height) v k).val.2
      · left
        simpa [endpointVertex, hb] using hp
      · right
        simpa [endpointVertex, hb] using hp⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij => honeycombIncidentEndpoint_bond_injective v (congrArg Subtype.val hij),
      fun ⟨e, he⟩ => ?_⟩
    rcases he with ht | hh
    · let p : IncidentEndpoint (honeycombLabelledBondTail (width := width) (height := height))
          honeycombLabelledBondHead v := ⟨(e, false), ht⟩
      refine ⟨honeycombIncidentEndpointEquiv v p, Subtype.ext ?_⟩
      change ((honeycombIncidentEndpointEquiv v).symm (honeycombIncidentEndpointEquiv v p)).val.1 =
        e
      rw [Equiv.symm_apply_apply]
    · let p : IncidentEndpoint (honeycombLabelledBondTail (width := width) (height := height))
          honeycombLabelledBondHead v := ⟨(e, true), hh⟩
      refine ⟨honeycombIncidentEndpointEquiv v p, Subtype.ext ?_⟩
      change ((honeycombIncidentEndpointEquiv v).symm (honeycombIncidentEndpointEquiv v p)).val.1 =
        e
      rw [Equiv.symm_apply_apply]
  rw [← Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_fin]

/-- On a torus of positive `width` and even `height ≥ 2`, twice the number of labelled brick-wall
bonds equals `3 * width * height`. -/
theorem two_mul_card_honeycombLabelledBond [Fact (Even height)] :
    2 * Fintype.card (HoneycombLabelledBond width height) = 3 * (width * height) := by
  have hshift :
      Fintype.card {v : TorusVertex width height // honeycombUp width height v} =
        Fintype.card {v : TorusVertex width height // ¬ honeycombUp width height v} := by
    refine Fintype.card_congr
      { toFun := fun v => ⟨(v.val.1, v.val.2 + 1),
        fun h => (honeycombUp_add_snd v.val).mp h v.property⟩
        invFun := fun v => ⟨(v.val.1, v.val.2 - 1), by
          by_contra h
          have := (honeycombUp_add_snd (width := width) (height :=
              height) (v.val.1, v.val.2 - 1)).mpr h
          simp only [sub_add_cancel] at this
          exact v.property this⟩
        left_inv := fun v => Subtype.ext (Prod.ext rfl (add_sub_cancel_right _ _))
        right_inv := fun v => Subtype.ext (Prod.ext rfl (sub_add_cancel _ _)) }
  have hsum := Fintype.card_subtype_compl (fun v : TorusVertex width height =>
    honeycombUp width height v)
  have hcardV : Fintype.card (TorusVertex width height) = width * height := by
    simp [TorusVertex, ZMod.card]
  rw [Fintype.card_sum, hcardV]
  omega

/-- When both `width` and `height` are even and positive, every labelled bond of the brick-wall
honeycomb joins an even-parity site to an odd-parity site (the multigraph is bipartite). -/
theorem honeycombLabelledBond_bipartite [Fact (Even width)] [Fact (Even height)]
    (e : HoneycombLabelledBond width height) :
    honeycombUp width height (honeycombLabelledBondTail e) ↔
      ¬ honeycombUp width height (honeycombLabelledBondHead e) := by
  rcases e with v | ⟨v, _⟩
  · have h := honeycombUp_add_fst (width := width) (height := height) v
    tauto
  · have h := honeycombUp_add_snd (width := width) (height := height) v
    tauto

omit [NeZero width] in
/-- For all `width ≥ 2` and even `height ≥ 2` (in particular, all even `width, height ≥ 2`),
every labelled bond of the brick-wall honeycomb is loop-free. -/
theorem honeycombLabelledBond_tail_ne_head [Fact (1 < width)] [Fact (Even height)]
    (e : HoneycombLabelledBond width height) :
    honeycombLabelledBondTail e ≠ honeycombLabelledBondHead e := by
  have : Fact (1 < height) := ⟨one_lt_of_neZero_even Fact.out⟩
  rcases e with v | ⟨v, _⟩
  · intro h
    have h1 : v.1 = v.1 + 1 := (Prod.ext_iff.mp h).1
    exact (one_ne_zero : (1 : ZMod width) ≠ 0) (by linear_combination -h1)
  · intro h
    have h2 : v.2 = v.2 + 1 := (Prod.ext_iff.mp h).2
    exact (one_ne_zero : (1 : ZMod height) ≠ 0) (by linear_combination -h2)

variable (width height)

/-- The cluster-state PEPS on the labelled brick-wall honeycomb multigraph, placing the copy
tensor at every site and the Hadamard matrix on every labelled bond.
Source: arXiv:2011.12127, Section IV, line 1445. -/
noncomputable def honeycombMultigraphStateCoeff (σ : TorusVertex width height → Fin 2) : ℂ :=
  multigraphGraphStateCoeff (honeycombLabelledBondTail (width := width) (height := height))
    honeycombLabelledBondHead σ

/-- The stabilizer `X_v` times `Z` on the opposite endpoint of each of the three incident
labelled bonds of `v` in the brick-wall honeycomb multigraph.
Source: arXiv:2011.12127, Section IV, line 1445. -/
def honeycombMultigraphStabilizer (v : TorusVertex width height)
    (ψ : (TorusVertex width height → Fin 2) → ℂ) :
    (TorusVertex width height → Fin 2) → ℂ :=
  graphStabilizer (honeycombLabelledBondTail (width := width) (height := height))
    honeycombLabelledBondHead v ψ

/-- The commuting stabilizer parent Hamiltonian `-∑_v K_v` of the brick-wall honeycomb cluster
state on the labelled multigraph. Source: arXiv:2011.12127, Section IV, line 1445, with the sign
fixed as recorded in `docs/paper-gaps/rmp_honeycomb_cluster_peps.tex`. -/
def honeycombMultigraphHamiltonian (ψ : (TorusVertex width height → Fin 2) → ℂ) :
    (TorusVertex width height → Fin 2) → ℂ :=
  graphHamiltonian (honeycombLabelledBondTail (width := width) (height := height))
    honeycombLabelledBondHead ψ

/-- Source: arXiv:2011.12127, Section IV, line 1445.
Exact contraction formula for the brick-wall honeycomb cluster PEPS on the labelled multigraph,
for all positive `width` and `height`. -/
theorem honeycombMultigraphStateCoeff_eq_circuitSign (σ : TorusVertex width height → Fin 2) :
    honeycombMultigraphStateCoeff width height σ =
      Complex.invSqrtTwo ^ Fintype.card (HoneycombLabelledBond width height) *
        graphCircuitSign (honeycombLabelledBondTail (width := width) (height := height))
          honeycombLabelledBondHead σ :=
  multigraphGraphStateCoeff_eq_circuitSign _ _ σ

/-- The brick-wall honeycomb multigraph cluster state is nonzero for all positive `width` and
`height`. -/
theorem honeycombMultigraphStateCoeff_ne_zero :
    honeycombMultigraphStateCoeff width height ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ => 0)
  rw [honeycombMultigraphStateCoeff_eq_circuitSign] at h0
  simp [graphCircuitSign, Complex.invSqrtTwo_ne_zero] at h0

/-- For every positive `width` and even `height ≥ 2`, the vertex copy tensor of the brick-wall
honeycomb multigraph is not injective at any site (it maps `2^3 = 8` virtual basis vectors into
`ℂ^2`). -/
theorem not_linearIndependent_honeycombMultigraphCopyTensor [Fact (Even height)]
    (v : TorusVertex width height) :
    ¬ LinearIndependent ℂ (multigraphCopyTensor
      (honeycombLabelledBondTail (width := width) (height := height))
      honeycombLabelledBondHead v) :=
  not_linearIndependent_multigraphCopyTensor _ _ v (by
    rw [card_honeycombIncidentEndpoint]
    omega)

section StabilizerAndHamiltonian

variable [Fact (1 < width)] [Fact (Even height)]

/-- Source: arXiv:2011.12127, Section IV, line 1445.
Explicit three-bond Pauli action of the honeycomb multigraph stabilizer at site `v`, holding for
all `width ≥ 2` and even `height ≥ 2` (including `width = 2` and `height = 2`). At `width = 2`,
the two horizontal `Z` factors sit on the same neighbour and cancel. -/
theorem honeycombMultigraphStabilizer_apply (v : TorusVertex width height)
    (ψ : (TorusVertex width height → Fin 2) → ℂ) (s : TorusVertex width height → Fin 2) :
    honeycombMultigraphStabilizer width height v ψ s =
      (-1 : ℂ) ^ ((s (v.1 + 1, v.2)).val + (s (v.1 - 1, v.2)).val +
        (s (honeycombBrickVertical v)).val) * ψ (graphFlip v s) := by
  rw [honeycombMultigraphStabilizer, graphStabilizer]
  congr 1
  unfold graphNeighborSign
  rw [Fintype.prod_sum_type]
  have hhoriz :
      (∏ u : TorusVertex width height,
        if u = v then (-1 : ℂ) ^ (s (u.1 + 1, u.2)).val
        else if (u.1 + 1, u.2) = v then (-1 : ℂ) ^ (s u).val else 1) =
      (-1 : ℂ) ^ (s (v.1 + 1, v.2)).val * (-1 : ℂ) ^ (s (v.1 - 1, v.2)).val := by
    have hsplit : ∀ u : TorusVertex width height,
        (if u = v then (-1 : ℂ) ^ (s (u.1 + 1, u.2)).val
         else if (u.1 + 1, u.2) = v then (-1 : ℂ) ^ (s u).val else 1) =
        (if u = v then (-1 : ℂ) ^ (s (u.1 + 1, u.2)).val else 1) *
          (if u = (v.1 - 1, v.2) then (-1 : ℂ) ^ (s u).val else 1) := by
      intro u
      have hu : (u.1 + 1, u.2) = v ↔ u = (v.1 - 1, v.2) := by
        simp only [Prod.ext_iff, ← eq_sub_iff_add_eq]
      have hne : v ≠ (v.1 - 1, v.2) := fun h => by
        have h1 : v.1 = v.1 - 1 := (Prod.ext_iff.mp h).1
        exact (one_ne_zero : (1 : ZMod width) ≠ 0) (by linear_combination h1)
      simp only [hu]
      by_cases h1 : u = v
      · subst h1
        simp [hne]
      · simp [h1]
    simp only [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hvert :
      (∏ u : {u : TorusVertex width height // honeycombUp width height u},
        if u.val = v then (-1 : ℂ) ^ (s (u.val.1, u.val.2 + 1)).val
        else if (u.val.1, u.val.2 + 1) = v then (-1 : ℂ) ^ (s u.val).val else 1) =
      (-1 : ℂ) ^ (s (honeycombBrickVertical v)).val := by
    by_cases hv : honeycombUp width height v
    · rw [Finset.prod_eq_single ⟨v, hv⟩]
      · simp [honeycombBrickVertical, hv]
      · rintro ⟨u, hu⟩ _ hne
        have h1 : u ≠ v := fun h => hne (Subtype.ext h)
        have h2 : (u.1, u.2 + 1) ≠ v := fun h => by
          rw [← h] at hv
          exact (honeycombUp_add_snd u).mp hv hu
        simp [h1, h2]
      · simp
    · have hu0 : honeycombUp width height (v.1, v.2 - 1) := by
        by_contra h
        have := (honeycombUp_add_snd (width := width) (height := height) (v.1, v.2 - 1)).mpr h
        simp only [sub_add_cancel] at this
        exact hv this
      rw [Finset.prod_eq_single ⟨(v.1, v.2 - 1), hu0⟩]
      · have hne : (v.1, v.2 - 1) ≠ v := fun h => by
          have : Fact (1 < height) := ⟨one_lt_of_neZero_even Fact.out⟩
          have h2 := (Prod.ext_iff.mp h).2
          simp at h2
        simp [honeycombBrickVertical, hv, hne]
      · rintro ⟨u, hu⟩ _ hne
        have h1 : u ≠ v := fun h => hv (h ▸ hu)
        have h2 : (u.1, u.2 + 1) ≠ v := fun h => by
          obtain ⟨hx, hy⟩ := Prod.ext_iff.mp h
          exact hne (Subtype.ext (Prod.ext hx (eq_sub_of_add_eq hy)))
        simp [h1, h2]
      · simp
  change (∏ u : TorusVertex width height,
      if u = v then (-1 : ℂ) ^ (s (u.1 + 1, u.2)).val
      else if (u.1 + 1, u.2) = v then (-1 : ℂ) ^ (s u).val else 1) *
    (∏ u : {u : TorusVertex width height // honeycombUp width height u},
      if u.val = v then (-1 : ℂ) ^ (s (u.val.1, u.val.2 + 1)).val
      else if (u.val.1, u.val.2 + 1) = v then (-1 : ℂ) ^ (s u.val).val else 1) = _
  rw [hhoriz, hvert, pow_add, pow_add]

/-- The brick-wall honeycomb multigraph stabilizers commute pairwise for all `width ≥ 2` and
even `height ≥ 2`. Source: arXiv:2011.12127, Section IV, line 1445. -/
theorem honeycombMultigraphStabilizer_comm (v w : TorusVertex width height)
    (ψ : (TorusVertex width height → Fin 2) → ℂ) :
    honeycombMultigraphStabilizer width height v (honeycombMultigraphStabilizer width height w ψ) =
      honeycombMultigraphStabilizer width height w
        (honeycombMultigraphStabilizer width height v ψ) :=
  graphStabilizer_comm _ _ honeycombLabelledBond_tail_ne_head v w ψ

/-- The brick-wall honeycomb multigraph cluster state is a `+1` eigenstate of every stabilizer
`K_v`, for all `width ≥ 2` and even `height ≥ 2` (including `width = 2` and `height = 2`). -/
theorem honeycombMultigraphStabilizer_stateCoeff (v : TorusVertex width height) :
    honeycombMultigraphStabilizer width height v (honeycombMultigraphStateCoeff width height) =
      honeycombMultigraphStateCoeff width height := by
  have hfun : honeycombMultigraphStateCoeff width height =
      Complex.invSqrtTwo ^ Fintype.card (HoneycombLabelledBond width height) •
        graphCircuitSign (honeycombLabelledBondTail (width := width) (height := height))
          honeycombLabelledBondHead :=
    funext (honeycombMultigraphStateCoeff_eq_circuitSign width height)
  rw [hfun]
  exact (graphStabilizer_fixed_iff _ _ honeycombLabelledBond_tail_ne_head _).mpr ⟨_, rfl⟩ v

/-- The common `+1` eigenspace of the brick-wall honeycomb multigraph stabilizers is the line of
`honeycombMultigraphStateCoeff`, for all `width ≥ 2` and even `height ≥ 2`. -/
theorem honeycombMultigraphStabilizer_fixed_iff (ψ : (TorusVertex width height → Fin 2) → ℂ) :
    (∀ v, honeycombMultigraphStabilizer width height v ψ = ψ) ↔
      ∃ c : ℂ, ψ = c • honeycombMultigraphStateCoeff width height := by
  have hfun : honeycombMultigraphStateCoeff width height =
      Complex.invSqrtTwo ^ Fintype.card (HoneycombLabelledBond width height) •
        graphCircuitSign (honeycombLabelledBondTail (width := width) (height := height))
          honeycombLabelledBondHead :=
    funext (honeycombMultigraphStateCoeff_eq_circuitSign width height)
  simp only [honeycombMultigraphStabilizer]
  rw [graphStabilizer_fixed_iff _ _ honeycombLabelledBond_tail_ne_head, hfun]
  have hk : Complex.invSqrtTwo ^ Fintype.card (HoneycombLabelledBond width height) ≠ 0 :=
    pow_ne_zero _ Complex.invSqrtTwo_ne_zero
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c / _, by rw [smul_smul, div_mul_cancel₀ _ hk]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, smul_smul _ _ _⟩

/-- The brick-wall honeycomb multigraph parent Hamiltonian `-∑_v K_v` is bounded below by `-|V|`,
for all `width ≥ 2` and even `height ≥ 2`. -/
theorem neg_card_mul_le_re_honeycombMultigraphHamiltonian
    (ψ : (TorusVertex width height → Fin 2) → ℂ) :
    -(Fintype.card (TorusVertex width height) : ℝ) * ∑ s, Complex.normSq (ψ s) ≤
      (∑ s, star (ψ s) * honeycombMultigraphHamiltonian width height ψ s).re :=
  neg_card_mul_le_re_sum_star_mul_graphHamiltonian _ _ honeycombLabelledBond_tail_ne_head ψ

/-- Source: arXiv:2011.12127, Section IV, line 1445.
For all `width ≥ 2` and even `height ≥ 2` (in particular, all even `width, height ≥ 2`, including
`width = 2` and `height = 2`), the brick-wall honeycomb multigraph cluster state is the unique
ground state (up to scale) of the commuting parent Hamiltonian `-∑_v K_v`. -/
theorem honeycombMultigraphHamiltonian_eq_neg_card_smul_iff
    (ψ : (TorusVertex width height → Fin 2) → ℂ) :
    honeycombMultigraphHamiltonian width height ψ =
        -(Fintype.card (TorusVertex width height) : ℂ) • ψ ↔
      ∃ c : ℂ, ψ = c • honeycombMultigraphStateCoeff width height := by
  rw [honeycombMultigraphHamiltonian,
    graphHamiltonian_eq_neg_card_smul_iff _ _ honeycombLabelledBond_tail_ne_head]
  exact honeycombMultigraphStabilizer_fixed_iff width height ψ

end StabilizerAndHamiltonian

/-! ### Agreement with the simple-graph honeycomb for `width ≥ 3` -/

section SimpleGraphAgreement

variable [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (Even height)]

omit [NeZero width] [Fact (1 < width)] in
private theorem two_ne_zero_zmod_width : (2 : ZMod width) ≠ 0 := by
  intro h
  have hdvd := (ZMod.natCast_eq_zero_iff 2 width).mp (by exact_mod_cast h)
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  have hlt : 2 < width := Fact.out
  omega

open Classical in
/-- For `width ≥ 3` and even `height ≥ 2`, the labelled bonds of the brick-wall honeycomb
multigraph are in bijection with the edges of the simple graph `honeycombGraph width height`. -/
noncomputable def honeycombLabelledBondEquivEdge :
    HoneycombLabelledBond width height ≃ Edge (honeycombGraph width height) where
  toFun e :=
    match e with
    | Sum.inl v => ManyBody.Edge.ofAdj (G := honeycombGraph width height)
        (u := v) (v := (v.1 + 1, v.2)) (Or.inl ⟨rfl, Or.inl rfl⟩)
    | Sum.inr ⟨v, hv⟩ => ManyBody.Edge.ofAdj (G := honeycombGraph width height)
        (u := v) (v := (v.1, v.2 + 1)) (Or.inr ⟨rfl, Or.inl ⟨rfl, hv⟩⟩)
  invFun e :=
    if h1 : e.val.1.2 = e.val.2.2 then
      if e.val.2.1 = e.val.1.1 + 1 then Sum.inl e.val.1 else Sum.inl e.val.2
    else if h2 : honeycombUp width height e.val.1 then
      Sum.inr ⟨e.val.1, h2⟩
    else
      Sum.inr ⟨e.val.2, by
        have hadj := e.property.2
        rcases hadj with ⟨hy, _⟩ | ⟨_, ⟨_, hu⟩ | ⟨_, hu⟩⟩
        · exact absurd hy h1
        · exact absurd hu h2
        · exact hu⟩
  left_inv e := by
    have h2ne : (2 : ZMod width) ≠ 0 := two_ne_zero_zmod_width width
    rcases e with v | ⟨v, hv⟩
    · dsimp only
      have hend := ManyBody.Edge.ofAdj_endpoints
        (G := honeycombGraph width height) (u := v) (v := (v.1 + 1, v.2))
        (Or.inl ⟨rfl, Or.inl rfl⟩)
      rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp [ha, hb]
      · have hne : v.1 ≠ (v.1 + 1) + 1 := by
          intro h
          apply h2ne
          linear_combination -h
        simp [ha, hb, hne]
    · dsimp only
      have hend := ManyBody.Edge.ofAdj_endpoints
        (G := honeycombGraph width height) (u := v) (v := (v.1, v.2 + 1))
        (Or.inr ⟨rfl, Or.inl ⟨rfl, hv⟩⟩)
      rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hy : v.2 ≠ v.2 + 1 := by simp
        simp [ha, hb, hy, hv]
      · have hy : v.2 + 1 ≠ v.2 := by simp
        have hnot : ¬ honeycombUp width height (v.1, v.2 + 1) :=
          fun h => (honeycombUp_add_snd v).mp h hv
        simp [ha, hb, hy, hnot]
  right_inv e := by
    have hadj := e.property.2
    dsimp only
    rcases hadj with ⟨hy, h1 | h1⟩ | ⟨hx, ⟨h1, hu⟩ | ⟨h1, hu⟩⟩
    · simp only [hy, h1, ↓reduceIte]
      exact ManyBody.Edge.ofAdj_eq_of_endpoints _ e
        (Or.inl ⟨rfl, Prod.ext h1.symm hy⟩)
    · have hne : e.val.2.1 ≠ e.val.1.1 + 1 := by
        intro h
        apply two_ne_zero_zmod_width width
        have : (2 : ZMod width) = (e.val.1.1 + 1) - e.val.2.1 + (e.val.2.1 + 1 - e.val.1.1) :=
            by ring
        rw [this, ← h, sub_self, zero_add, ← h1, sub_self]
      simp only [hy, hne, ↓reduceIte]
      exact ManyBody.Edge.ofAdj_eq_of_endpoints _ e
        (Or.inr ⟨rfl, Prod.ext h1.symm hy.symm⟩)
    · have hne : e.val.1.2 ≠ e.val.2.2 := by
        rw [h1]
        intro h
        exact (one_ne_zero : (1 : ZMod height) ≠ 0) (by linear_combination -h)
      simp only [hne, hu, ↓reduceDIte]
      exact ManyBody.Edge.ofAdj_eq_of_endpoints _ e
        (Or.inl ⟨rfl, Prod.ext hx h1.symm⟩)
    · have hne : e.val.1.2 ≠ e.val.2.2 := by
        rw [h1]
        intro h
        exact (one_ne_zero : (1 : ZMod height) ≠ 0) (by linear_combination h)
      have hnot : ¬ honeycombUp width height e.val.1 := by
        have hab : e.val.1 = (e.val.2.1, e.val.2.2 + 1) := Prod.ext hx h1
        rw [hab]
        exact fun h => (honeycombUp_add_snd e.val.2).mp h hu
      simp only [hne, hnot, ↓reduceDIte]
      exact ManyBody.Edge.ofAdj_eq_of_endpoints _ e
        (Or.inr ⟨rfl, Prod.ext hx.symm h1.symm⟩)

private theorem honeycombLabelledBondEquivEdge_endpoints (e : HoneycombLabelledBond width height) :
    ((honeycombLabelledBondEquivEdge width height e).val.1 = honeycombLabelledBondTail e ∧
      (honeycombLabelledBondEquivEdge width height e).val.2 = honeycombLabelledBondHead e) ∨
    ((honeycombLabelledBondEquivEdge width height e).val.1 = honeycombLabelledBondHead e ∧
      (honeycombLabelledBondEquivEdge width height e).val.2 = honeycombLabelledBondTail e) := by
  rcases e with v | ⟨v, hv⟩
  · exact ManyBody.Edge.ofAdj_endpoints (G := honeycombGraph width height)
      (u := v) (v := (v.1 + 1, v.2)) (Or.inl ⟨rfl, Or.inl rfl⟩)
  · exact ManyBody.Edge.ofAdj_endpoints (G := honeycombGraph width height)
      (u := v) (v := (v.1, v.2 + 1)) (Or.inr ⟨rfl, Or.inl ⟨rfl, hv⟩⟩)

/-- For `width ≥ 3` and even `height ≥ 2`, the labelled-multigraph honeycomb cluster PEPS agrees
identically with the simple-graph `honeycombClusterPEPS`. -/
theorem honeycombMultigraphStateCoeff_eq_stateCoeff :
    honeycombMultigraphStateCoeff width height =
      stateCoeff (honeycombClusterPEPS width height) := by
  funext σ
  rw [honeycombMultigraphStateCoeff_eq_circuitSign, stateCoeff_honeycombClusterPEPS,
    Pi.smul_apply, smul_eq_mul, Fintype.card_congr (honeycombLabelledBondEquivEdge width height)]
  congr 1
  unfold graphCircuitSign
  refine Fintype.prod_equiv (honeycombLabelledBondEquivEdge width height) _ _ fun e => ?_
  dsimp only
  rcases honeycombLabelledBondEquivEdge_endpoints width height e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, mul_comm]

/-- For `width ≥ 3` and even `height ≥ 2`, the labelled-multigraph honeycomb stabilizer agrees
identically with the simple-graph `honeycombStabilizer`. -/
theorem honeycombMultigraphStabilizer_eq (v : TorusVertex width height) :
    honeycombMultigraphStabilizer width height v = honeycombStabilizer width height v := by
  funext ψ s
  rw [honeycombMultigraphStabilizer_apply, honeycombStabilizer_apply,
    honeycombGraph_neighborFinset]
  have h1 : (1 : ZMod width) ≠ 0 := one_ne_zero
  have h2 : (2 : ZMod width) ≠ 0 := two_ne_zero_zmod_width width
  have hvert : (honeycombVertical width height v).1 = v.1 := by
    unfold honeycombVertical
    split_ifs <;> rfl
  have hmem1 : (v.1 - 1, v.2) ∉ ({honeycombVertical width height v} :
      Finset (TorusVertex width height)) := by
    intro h
    rw [Finset.mem_singleton, Prod.ext_iff, hvert] at h
    exact h1 (by simpa using h.1)
  have hmem2 : (v.1 + 1, v.2) ∉ ({(v.1 - 1, v.2), honeycombVertical width height v} :
      Finset (TorusVertex width height)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, hvert] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · apply h2
      have : (2 : ZMod width) = (v.1 + 1) - (v.1 - 1) := by ring
      rw [this, h, sub_self]
    · simp at h
  rw [Finset.prod_insert hmem2, Finset.prod_insert hmem1, Finset.prod_singleton]
  have hveq : honeycombBrickVertical v = honeycombVertical width height v := rfl
  rw [hveq, pow_add, pow_add]
  ring

end SimpleGraphAgreement

end HoneycombMultigraph

end PEPS
end TNLean
