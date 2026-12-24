/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.Classical
public import TNLean.PEPS.Examples.Cluster.ClusterStabilizer
public import TNLean.PEPS.Examples.CZX.CZXOnSiteSymmetry
public import TNLean.PEPS.Examples.GHZ
public import TNLean.PEPS.Tensor.Torus.TorusLabelledOpenCoefficient

/-!
# Small-torus multigraph PEPS: GHZ, cluster, CZX, and classical models

**Source.** Cirac, Pérez-García, Schuch, Verstraete 2021 (arXiv:2011.12127), Appendix A,
"Two dimensions: PEPS", `Papers/2011.12127/TN-Review-main.tex` lines 2415–2516, and
Chen, Liu, Wen 2011 (arXiv:1106.4752), `References/1106.4752/source/dDSPTmodel.tex`
lines 270–323.

**Formalized here.** On the labelled torus multigraph `TorusLabelledBond width height`, every site
carries four distinct incident virtual legs (ordered top, right, down, left) for **all** positive
periods `width, height ≥ 1` (`[NeZero width] [NeZero height]`), retaining parallel bonds when
`width = 2` or `height = 2` and both incidences of self-loops when `width = 1` or `height = 1`.
This removes the simple-graph size restriction `width, height ≥ 3` recorded in
`docs/paper-gaps/rmp_peps_examples_small_torus.tex` for four Appendix A models:

* **GHZ state** (`labelledTorusStateCoeff_ghz`): exact GHZ superposition for all `width, height ≥ 1`
  and agreement with `ghzPEPS` for `width, height ≥ 2`.
* **Cluster state** (`labelledTorusStateCoeff_cluster`): exact controlled-`Z` contraction
  $2^{-wh}\prod_e (-1)^{\sigma_{\mathrm{tail}(e)}\sigma_{\mathrm{head}(e)}}$ over all labelled
  bonds for all `width, height ≥ 1`, including explicit parallel-bond cancellation at `width = 2`,
  self-loop phases at `width = 1`, nonvanishing, agreement with `clusterPEPS` (`w, h ≥ 3`),
  and stabilizer uniqueness for all `width, height ≥ 2`.
* **CZX state** (`labelledTorusStateCoeff_czx`): exact plaquette-GHZ indicator for all
  `width, height ≥ 1`, nonvanishing, on-site `U_{CZX}` invariance for all `width, height ≥ 1`, and
  agreement with `czxPEPS` for `width, height ≥ 3`.
* **Classical Gibbs model** (`labelledTorusStateCoeff_classical`): exact Boltzmann weight
  $e^{-\beta H(\sigma)/2}$, explicit labelled-bond energy for symmetric interactions, squared
  modulus $e^{-\beta H(\sigma)}$, diagonal Gibbs expectation identity for all `width, height ≥ 1`,
  and agreement with `classicalPEPS` for `width, height ≥ 3`.

**Local fix (CZX bond orientation):** as in `TNLean/PEPS/Examples/CZX/CZX.lean`, the down and left
virtual pairs of `czxSiteTensor` are reversed (`czxSwappedSiteTensor`) so each bond identifies
`(a, b)` at one end with `(b, a)` at the other. Documented in
`docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*, Appendix A
- [arXiv:1106.4752](https://arxiv.org/abs/1106.4752) -- X. Chen, Z.-X. Liu, X.-G. Wen,
  *Two-dimensional symmetry-protected topological orders and their protected gapless edge
  excitations*
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix
open TNLean.Network.DependentBondNetwork

namespace TNLean
namespace PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]

/-! ### Four-leg site tensors on the labelled torus multigraph -/

section Core

open Classical in
/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` line 2415.
Place a four-leg site tensor `a` (virtual arguments ordered top, right, down, left) at each site
of the labelled torus multigraph `TorusLabelledBond width height`, retaining all four incidences
for every positive `width` and `height`. -/
noncomputable def labelledTorusSiteTensor {V Phys : Type*}
    (a : V → V → V → V → Phys → ℂ) (v : TorusVertex width height)
    (η : LocalConfig torusLabelledBondTail torusLabelledBondHead (fun _ => V) v) (s : Phys) : ℂ :=
  let c := torusLocalTupleEquiv v η
  a c.1 c.2.1 c.2.2.1 c.2.2.2 s

/-- Closed multigraph contraction of a four-leg site tensor on `TorusLabelledBond width height`
with arbitrary bond matrices `O`, retaining parallel bonds and self-loops for all positive
`width` and `height`. -/
noncomputable def labelledTorusBondStateCoeff {V Phys : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → V → V → Phys → ℂ) (O : TorusLabelledBond width height → Matrix V V ℂ)
    (σ : TorusVertex width height → Phys) : ℂ :=
  network torusLabelledBondTail torusLabelledBondHead (fun _ => V)
    (labelledTorusSiteTensor a) O σ

/-- Closed multigraph contraction of a four-leg site tensor on `TorusLabelledBond width height`
with identity contractions on every labelled bond, for all positive `width` and `height`.
Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` line 2415. -/
noncomputable def labelledTorusStateCoeff {V Phys : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → V → V → Phys → ℂ) (σ : TorusVertex width height → Phys) : ℂ :=
  labelledTorusBondStateCoeff a (fun _ => 1) σ

/-- The labelled-multigraph contraction with bond matrices `O` equals the oriented torus bond
network for all positive `width` and `height`. -/
theorem labelledTorusBondStateCoeff_eq_torusBondNetwork {V Phys : Type*}
    [Fintype V] [DecidableEq V] (a : V → V → V → V → Phys → ℂ)
    (O : TorusLabelledBond width height → Matrix V V ℂ)
    (σ : TorusVertex width height → Phys) :
    labelledTorusBondStateCoeff a O σ =
      torusBondNetwork (fun v c => a c.1 c.2.1 c.2.2.1 c.2.2.2 (σ v))
        (fun v => O (v, false)) (fun v => O (v, true)) :=
  labelledNetwork_eq_torusBondNetwork
    (fun v c => a c.1 c.2.1 c.2.2.1 c.2.2.2 (σ v)) O

/-- The labelled-multigraph contraction with identity bonds equals the identity-bond torus network
for all positive `width` and `height`. -/
theorem labelledTorusStateCoeff_eq_torusBondNetwork {V Phys : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → V → V → Phys → ℂ) (σ : TorusVertex width height → Phys) :
    labelledTorusStateCoeff a σ =
      torusBondNetwork (fun v c => a c.1 c.2.1 c.2.2.1 c.2.2.2 (σ v)) 1 1 :=
  labelledTorusBondStateCoeff_eq_torusBondNetwork a (fun _ => 1) σ

/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` line 2415.
For all positive `width` and `height`, the labelled-multigraph contraction of `a` is the sum over
independent horizontal and vertical bond index arrays `hb` and `vb`. -/
theorem labelledTorusStateCoeff_eq_sum {V Phys : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → V → V → Phys → ℂ) (σ : TorusVertex width height → Phys) :
    labelledTorusStateCoeff a σ =
      ∑ hb : TorusVertex width height → V, ∑ vb : TorusVertex width height → V,
        ∏ v, a (vb v) (hb v) (vb (v.1, v.2 - 1)) (hb (v.1 - 1, v.2)) (σ v) := by
  rw [labelledTorusStateCoeff_eq_torusBondNetwork, torusBondNetwork_one]

/-- When `width, height ≥ 3`, the labelled-multigraph contraction agrees identically with the
simple-graph torus PEPS contraction `stateCoeff (torusSiteTensor a)`. -/
theorem labelledTorusStateCoeff_eq_stateCoeff_torusSiteTensor
    [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (2 < height)]
    {D d : ℕ} (a : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ)
    (σ : TorusVertex width height → Fin d) :
    labelledTorusStateCoeff a σ = stateCoeff (torusSiteTensor a) σ := by
  rw [labelledTorusStateCoeff_eq_sum, stateCoeff_torusSiteTensor]

end Core

/-! ### GHZ state on the labelled torus multigraph -/

section GHZ

/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2417–2421.
On `TorusLabelledBond width height` for all positive `width` and `height` (including self-loops
at period `1` and parallel bonds at period `2`), the GHZ site tensor generates the unnormalized
GHZ state. -/
theorem labelledTorusStateCoeff_ghz {d : ℕ} (σ : TorusVertex width height → Fin d) :
    labelledTorusStateCoeff (ghzSiteTensor d) σ =
      ∑ i : Fin d, ∏ v, if σ v = i then 1 else 0 := by
  rw [labelledTorusStateCoeff_eq_sum, sum_prod_ghzSiteTensor]

/-- For `width, height ≥ 2`, the labelled-multigraph GHZ contraction agrees with `ghzPEPS`. -/
theorem labelledTorusStateCoeff_ghz_eq_stateCoeff [Fact (1 < width)] [Fact (1 < height)]
    {d : ℕ} (σ : TorusVertex width height → Fin d) :
    labelledTorusStateCoeff (ghzSiteTensor d) σ = stateCoeff (ghzPEPS width height d) σ := by
  rw [labelledTorusStateCoeff_ghz, stateCoeff_ghzPEPS]

end GHZ

/-! ### Cluster state on the labelled torus multigraph -/

section Cluster

/-- The controlled-`Z` sign product over all labelled torus bonds equals the vertex-indexed
product over right and up bonds, for all positive `width` and `height`. -/
theorem graphCircuitSign_torusLabelledBond (σ : TorusVertex width height → Fin 2) :
    graphCircuitSign (torusLabelledBondTail (width := width) (height := height))
        torusLabelledBondHead σ =
      ∏ v, (-1 : ℂ) ^ ((σ v).val * (σ (v.1 + 1, v.2)).val +
        (σ v).val * (σ (v.1, v.2 + 1)).val) := by
  unfold graphCircuitSign
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Fintype.prod_bool, torusLabelledBondTail, torusLabelledBondHead, ↓reduceIte,
    Bool.false_eq_true, pow_add]
  rw [mul_comm (σ (v.1, v.2 + 1)).val, mul_comm]

/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2424–2429.
On `TorusLabelledBond width height` for all positive `width` and `height`, the cluster tensor
contracts to $2^{-wh}\prod_e (-1)^{\sigma_{\mathrm{tail}(e)}\sigma_{\mathrm{head}(e)}}$,
retaining parallel bonds at period `2` and self-loops at period `1`. -/
theorem labelledTorusStateCoeff_cluster (σ : TorusVertex width height → Fin 2) :
    labelledTorusStateCoeff clusterSiteTensor σ =
      (2⁻¹ : ℂ) ^ (width * height) *
        ∏ e : TorusLabelledBond width height,
          (-1 : ℂ) ^ ((σ (torusLabelledBondTail e)).val * (σ (torusLabelledBondHead e)).val) := by
  rw [show (∏ e : TorusLabelledBond width height,
        (-1 : ℂ) ^ ((σ (torusLabelledBondTail e)).val * (σ (torusLabelledBondHead e)).val)) =
      ∏ v, (-1 : ℂ) ^ ((σ v).val * (σ (v.1 + 1, v.2)).val +
        (σ v).val * (σ (v.1, v.2 + 1)).val) from graphCircuitSign_torusLabelledBond σ]
  rw [labelledTorusStateCoeff_eq_sum, Fintype.sum_eq_single σ, Fintype.sum_eq_single σ]
  · have hsite : ∀ v : TorusVertex width height,
        clusterSiteTensor (σ v) (σ v) (σ (v.1, v.2 - 1)) (σ (v.1 - 1, v.2)) (σ v) =
          2⁻¹ * ((-1) ^ ((σ v).val * (σ (v.1, v.2 - 1)).val) *
            (-1) ^ ((σ v).val * (σ (v.1 - 1, v.2)).val)) := by
      intro v
      rw [clusterSiteTensor, ite_eq_left (show σ v = σ v ∧ σ v = σ v from ⟨rfl, rfl⟩),
        ← Complex.invSqrtTwo_mul_self]
      ring
    simp only [hsite, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, pow_add]
    have hcard : Fintype.card (TorusVertex width height) = width * height := by
      simp [TorusVertex, ZMod.card]
    have hdown :
        ∏ v : TorusVertex width height, (-1 : ℂ) ^ ((σ v).val * (σ (v.1, v.2 - 1)).val) =
        ∏ v : TorusVertex width height, (-1 : ℂ) ^ ((σ v).val * (σ (v.1, v.2 + 1)).val) :=
      (prod_torus_sub_snd fun a b => (-1 : ℂ) ^ ((σ a).val * (σ b).val)).trans
        (Finset.prod_congr rfl fun v _ => by rw [mul_comm])
    have hleft :
        ∏ v : TorusVertex width height, (-1 : ℂ) ^ ((σ v).val * (σ (v.1 - 1, v.2)).val) =
        ∏ v : TorusVertex width height, (-1 : ℂ) ^ ((σ v).val * (σ (v.1 + 1, v.2)).val) :=
      (prod_torus_sub_fst fun a b => (-1 : ℂ) ^ ((σ a).val * (σ b).val)).trans
        (Finset.prod_congr rfl fun v _ => by rw [mul_comm])
    rw [hcard, hdown, hleft]
    ring
  · intro vb hvb
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hvb
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right fun h => hv h.1)
  · intro hb hhb
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hhb
    exact Finset.sum_eq_zero fun vb _ =>
      Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right fun h => hv h.2)

/-- Equivalent vertex-indexed form of the labelled-multigraph cluster contraction for all
positive `width` and `height`. -/
theorem labelledTorusStateCoeff_cluster_eq_prod_vertex (σ : TorusVertex width height → Fin 2) :
    labelledTorusStateCoeff clusterSiteTensor σ =
      (2⁻¹ : ℂ) ^ (width * height) *
        ∏ v, (-1 : ℂ) ^ ((σ v).val * (σ (v.1 + 1, v.2)).val +
          (σ v).val * (σ (v.1, v.2 + 1)).val) := by
  rw [labelledTorusStateCoeff_cluster]
  exact congrArg _ (graphCircuitSign_torusLabelledBond σ)

/-- The labelled-multigraph cluster PEPS is nonzero for all positive `width` and `height`. -/
theorem labelledTorusStateCoeff_cluster_ne_zero :
    (labelledTorusStateCoeff (width := width) (height := height) clusterSiteTensor) ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ => 0)
  simp [labelledTorusStateCoeff_cluster] at h0

/-- At width two, the two parallel horizontal controlled-`Z` bonds on each row cancel
(`(-1)^2 = 1`), leaving only the vertical bond phases. -/
theorem labelledTorusStateCoeff_cluster_width_two (σ : TorusVertex 2 height → Fin 2) :
    labelledTorusStateCoeff clusterSiteTensor σ =
      (2⁻¹ : ℂ) ^ (2 * height) *
        ∏ v : TorusVertex 2 height, (-1 : ℂ) ^ ((σ v).val * (σ (v.1, v.2 + 1)).val) := by
  rw [labelledTorusStateCoeff_cluster_eq_prod_vertex]
  simp only [pow_add, Finset.prod_mul_distrib]
  have hhoriz :
      ∏ v : TorusVertex 2 height, (-1 : ℂ) ^ ((σ v).val * (σ (v.1 + 1, v.2)).val) = 1 := by
    rw [Fintype.prod_prod_type_right]
    refine Finset.prod_eq_one fun y _ => ?_
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.prod_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have h1 : (0 : ZMod 2) + 1 = 1 := rfl
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [h1, h2]
    rw [mul_comm (σ (1, y)).val (σ (0, y)).val, ← mul_pow]
    norm_num
  rw [hhoriz, one_mul]

/-- At width one, each horizontal self-loop contributes the single-site phase `(-1)^(σ v)`. -/
theorem labelledTorusStateCoeff_cluster_width_one (σ : TorusVertex 1 height → Fin 2) :
    labelledTorusStateCoeff clusterSiteTensor σ =
      (2⁻¹ : ℂ) ^ height *
        ∏ v : TorusVertex 1 height,
          (-1 : ℂ) ^ ((σ v).val + (σ v).val * (σ (v.1, v.2 + 1)).val) := by
  rw [labelledTorusStateCoeff_cluster_eq_prod_vertex, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have hv : (v.1 + 1, v.2) = v := Prod.ext (Subsingleton.elim _ _) rfl
  rw [hv]
  have hsq : (σ v).val * (σ v).val = (σ v).val := by
    generalize σ v = x
    fin_cases x <;> rfl
  rw [hsq]

/-- For `width, height ≥ 3`, the labelled-multigraph cluster state agrees with `clusterPEPS`. -/
theorem labelledTorusStateCoeff_cluster_eq_stateCoeff
    [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (2 < height)]
    (σ : TorusVertex width height → Fin 2) :
    labelledTorusStateCoeff clusterSiteTensor σ = stateCoeff (clusterPEPS width height) σ :=
  labelledTorusStateCoeff_eq_stateCoeff_torusSiteTensor clusterSiteTensor σ

/-- For all `width, height ≥ 2` (including width or height two), the common `+1` eigenspace of
the square-torus cluster stabilizers is the line spanned by the labelled-multigraph cluster
state. -/
theorem clusterStabilizer_fixed_labelledTorus_iff [Fact (1 < width)] [Fact (1 < height)]
    (ψ : (TorusVertex width height → Fin 2) → ℂ) :
    (∀ v, clusterStabilizer width height v ψ = ψ) ↔
      ∃ c : ℂ, ψ = c • labelledTorusStateCoeff clusterSiteTensor := by
  have heq : labelledTorusStateCoeff (width := width) (height := height) clusterSiteTensor =
      (2⁻¹ : ℂ) ^ (width * height) •
        graphCircuitSign (Sum.elim id id) (clusterBondTarget width height) := by
    funext s
    simp only [labelledTorusStateCoeff_cluster_eq_prod_vertex, Pi.smul_apply, smul_eq_mul,
      graphCircuitSign, Fintype.prod_sum_type, clusterBondTarget, Sum.elim_inl, Sum.elim_inr,
      id_eq, pow_add, Finset.prod_mul_distrib]
  have hne : ∀ e : TorusVertex width height ⊕ TorusVertex width height,
      Sum.elim id id e ≠ clusterBondTarget width height e := by
    rintro (⟨x, y⟩ | ⟨x, y⟩) <;> simp [clusterBondTarget]
  change (∀ v, graphStabilizer (Sum.elim id id) (clusterBondTarget width height) v ψ = ψ) ↔ _
  rw [graphStabilizer_fixed_iff _ _ hne, heq]
  have hc : (2⁻¹ : ℂ) ^ (width * height) ≠ 0 := pow_ne_zero _ (inv_ne_zero (by norm_num))
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c / (2⁻¹ : ℂ) ^ (width * height), by rw [smul_smul, div_mul_cancel₀ _ hc]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c * (2⁻¹ : ℂ) ^ (width * height), smul_smul _ _ _⟩

end Cluster

/-! ### CZX state on the labelled torus multigraph -/

section CZX

/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2502–2514.
The CZX site tensor with down and left virtual pairs reversed so that each bond matches the
opposite corner-qubit order of neighbouring sites (local fix documented in
`docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`). -/
def czxSwappedSiteTensor (t r b l : Fin 4) (s : Fin 16) : ℂ :=
  czxSiteTensor t r (czxBondSwap b) (czxBondSwap l) s

/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2502–2514;
arXiv:1106.4752, `References/1106.4752/source/dDSPTmodel.tex` lines 317–321.
On `TorusLabelledBond width height` for all positive `width` and `height` (every `2N × 2M` qubit
torus with `N, M ≥ 1`), the CZX PEPS is the product over plaquettes of the unnormalized four-qubit
GHZ states $\lvert 0000\rangle+\lvert 1111\rangle$. -/
theorem labelledTorusStateCoeff_czx (σ : TorusVertex width height → Fin 16) :
    labelledTorusStateCoeff czxSwappedSiteTensor σ =
      ∏ v, if czxTopRight (σ v) = czxTopLeft (σ (v.1 + 1, v.2)) ∧
          czxTopRight (σ v) = czxBottomRight (σ (v.1, v.2 + 1)) ∧
          czxTopRight (σ v) = czxBottomLeft (σ (v.1 + 1, v.2 + 1)) then 1 else 0 := by
  rw [labelledTorusStateCoeff_eq_sum,
    Fintype.sum_eq_single (fun v => czxBond (czxTopRight (σ v), czxBottomRight (σ v))),
    Fintype.sum_eq_single (fun v => czxBond (czxTopLeft (σ v), czxTopRight (σ v)))]
  · simp only [czxSwappedSiteTensor, czxSiteTensor, czxBondSwap_czxBond,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and, Finset.prod_boole,
      Finset.mem_univ, forall_const]
    have key := czx_bond_iff_plaquette (fun v => czxTopLeft (σ v)) (fun v => czxTopRight (σ v))
      (fun v => czxBottomRight (σ v)) (fun v => czxBottomLeft (σ v))
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (key.mp h1) h2
    · exact absurd (key.mpr h2) h1
    · rfl
  · intro vb hvb
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hvb
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right fun h => hv h.1)
  · intro hb hhb
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hhb
    exact Finset.sum_eq_zero fun vb _ =>
      Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right fun h => hv h.2.1)

/-- The labelled-multigraph CZX state is nonzero for all positive `width` and `height`: the
all-zero corner-qubit configuration has coefficient `1`. -/
theorem labelledTorusStateCoeff_czx_ne_zero :
    (labelledTorusStateCoeff (width := width) (height := height) czxSwappedSiteTensor) ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ => czxQubits ((0, 0), (0, 0)))
  rw [labelledTorusStateCoeff_czx] at h0
  simp [czxTopLeft, czxTopRight, czxBottomRight, czxBottomLeft] at h0

/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2502–2516;
arXiv:1106.4752, `References/1106.4752/source/dDSPTmodel.tex` lines 310–312.
The labelled-multigraph CZX state is invariant under the on-site symmetry `U_{CZX}` applied at
every site, for all positive `width` and `height`. -/
theorem onSiteOperator_czxOnSite_mulVec_labelledTorus :
    onSiteOperator czxOnSite *ᵥ
        labelledTorusStateCoeff (width := width) (height := height) czxSwappedSiteTensor =
      labelledTorusStateCoeff (width := width) (height := height) czxSwappedSiteTensor := by
  rw [czxOnSite_eq_monomial, onSiteOperator_monomial, Matrix.monomial_mulVec]
  funext σ'
  set σ := (Equiv.piCongrRight fun _ : TorusVertex width height => czxSiteFlip).symm σ' with hσ
  have hσ' : σ' = fun v => czxSiteFlip (σ v) := by
    funext v
    simp [hσ, czxSiteFlip_symm, Equiv.piCongrRight_symm_apply, czxSiteFlip_czxSiteFlip]
  rw [hσ', labelledTorusStateCoeff_czx, labelledTorusStateCoeff_czx,
    Finset.prod_boole, Finset.prod_boole]
  simp only [czxTopLeft_czxSiteFlip, czxTopRight_czxSiteFlip, czxBottomRight_czxSiteFlip,
    czxBottomLeft_czxSiteFlip, Fin.rev_inj]
  split_ifs with hc
  · rw [mul_one]
    exact prod_neg_one_pow_czxCZExponent σ fun v => hc v (Finset.mem_univ v)
  · rw [mul_zero]

/-- For `width, height ≥ 3`, the labelled-multigraph CZX state agrees with `czxPEPS`. -/
theorem labelledTorusStateCoeff_czx_eq_stateCoeff
    [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (2 < height)]
    (σ : TorusVertex width height → Fin 16) :
    labelledTorusStateCoeff czxSwappedSiteTensor σ = stateCoeff (czxPEPS width height) σ :=
  labelledTorusStateCoeff_eq_stateCoeff_torusSiteTensor czxSwappedSiteTensor σ

end CZX

/-! ### Classical Gibbs model on the labelled torus multigraph -/

section ClassicalModel

variable {q : ℕ}

/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2483–2493.
On `TorusLabelledBond width height` for all positive `width` and `height`, the classical-model
tensor contracts to $e^{-\beta H(\sigma)/2}$ without assuming symmetry of `h`. -/
theorem labelledTorusStateCoeff_classical (β : ℝ) (h : Fin q → Fin q → ℝ)
    (σ : TorusVertex width height → Fin q) :
    labelledTorusStateCoeff (classicalSiteTensor β h) σ =
      (Real.exp (-(β / 2 * classicalEnergy h σ)) : ℂ) := by
  rw [labelledTorusStateCoeff_eq_sum, Fintype.sum_eq_single σ, Fintype.sum_eq_single σ]
  · have hsite : ∀ v : TorusVertex width height,
        classicalSiteTensor β h (σ v) (σ v) (σ (v.1, v.2 - 1)) (σ (v.1 - 1, v.2)) (σ v) =
          (Real.exp (-(β / 2 * (h (σ v) (σ (v.1 - 1, v.2)) +
            h (σ v) (σ (v.1, v.2 - 1))))) : ℂ) := by
      intro v
      rw [classicalSiteTensor, ite_eq_left (show σ v = σ v ∧ σ v = σ v from ⟨rfl, rfl⟩),
        classicalBondMatrix, classicalBondMatrix, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    simp only [hsite]
    rw [← Complex.ofReal_prod, ← Real.exp_sum, classicalEnergy, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
  · intro vb hvb
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hvb
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right fun h' => hv h'.1)
  · intro hb hhb
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hhb
    exact Finset.sum_eq_zero fun vb _ =>
      Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right fun h' => hv h'.2)

/-- For a symmetric interaction `h`, the classical energy equals the sum of
`h (σ (tail e)) (σ (head e))` over all labelled torus bonds `e`, for all positive `width` and
`height`. -/
theorem classicalEnergy_eq_sum_labelledBond (h : Fin q → Fin q → ℝ)
    (hsym : ∀ i j, h i j = h j i) (σ : TorusVertex width height → Fin q) :
    classicalEnergy h σ =
      ∑ e : TorusLabelledBond width height,
        h (σ (torusLabelledBondTail e)) (σ (torusLabelledBondHead e)) := by
  rw [classicalEnergy, Finset.sum_add_distrib]
  have h1 :
      ∑ v : TorusVertex width height, h (σ v) (σ (v.1 - 1, v.2)) =
        ∑ v : TorusVertex width height, h (σ v) (σ (v.1 + 1, v.2)) := by
    refine (Fintype.sum_equiv (Equiv.addRight ((1, 0) : TorusVertex width height))
      (fun u => h (σ (u.1 + 1, u.2)) (σ u)) (fun v => h (σ v) (σ (v.1 - 1, v.2))) fun u => by
        simp only [Equiv.coe_addRight,
          show u + (1, 0) = (u.1 + 1, u.2) from Prod.ext rfl (add_zero _),
          add_sub_cancel_right]).symm.trans ?_
    exact Finset.sum_congr rfl fun v _ => hsym _ _
  have h2 :
      ∑ v : TorusVertex width height, h (σ v) (σ (v.1, v.2 - 1)) =
        ∑ v : TorusVertex width height, h (σ (v.1, v.2 + 1)) (σ v) :=
    (Fintype.sum_equiv (Equiv.addRight ((0, 1) : TorusVertex width height))
      (fun u => h (σ (u.1, u.2 + 1)) (σ u)) (fun v => h (σ v) (σ (v.1, v.2 - 1))) fun u => by
        simp only [Equiv.coe_addRight,
          show u + (0, 1) = (u.1, u.2 + 1) from Prod.ext (add_zero _) rfl,
          add_sub_cancel_right]).symm
  rw [h1, h2, ← Finset.sum_add_distrib,
    Fintype.sum_prod_type (f := fun e : TorusLabelledBond width height =>
      h (σ (torusLabelledBondTail e)) (σ (torusLabelledBondHead e)))]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Fintype.sum_bool, torusLabelledBondTail, torusLabelledBondHead, ↓reduceIte,
    Bool.false_eq_true]
  ring

/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2483–2493.
For a symmetric interaction `h` and all positive `width` and `height`, the classical-model PEPS
coefficient is $e^{-(\beta/2)\sum_e h(\sigma_{\mathrm{tail}(e)},\sigma_{\mathrm{head}(e)})}$. -/
theorem labelledTorusStateCoeff_classical_of_symm (β : ℝ) (h : Fin q → Fin q → ℝ)
    (hsym : ∀ i j, h i j = h j i) (σ : TorusVertex width height → Fin q) :
    labelledTorusStateCoeff (classicalSiteTensor β h) σ =
      (Real.exp (-(β / 2 * ∑ e : TorusLabelledBond width height,
        h (σ (torusLabelledBondTail e)) (σ (torusLabelledBondHead e)))) : ℂ) := by
  rw [labelledTorusStateCoeff_classical, classicalEnergy_eq_sum_labelledBond h hsym]

/-- The squared modulus of the labelled-multigraph classical PEPS coefficient is the Boltzmann
weight $e^{-\beta H(\sigma)}$ for all positive `width` and `height`. -/
theorem normSq_labelledTorusStateCoeff_classical (β : ℝ) (h : Fin q → Fin q → ℝ)
    (σ : TorusVertex width height → Fin q) :
    Complex.normSq (labelledTorusStateCoeff (classicalSiteTensor β h) σ) =
      Real.exp (-(β * classicalEnergy h σ)) := by
  have hconj :
      conj (labelledTorusStateCoeff (classicalSiteTensor β h) σ) *
          labelledTorusStateCoeff (classicalSiteTensor β h) σ =
        (Real.exp (-(β * classicalEnergy h σ)) : ℂ) := by
    rw [labelledTorusStateCoeff_classical, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 2
    ring
  exact Complex.ofReal_inj.mp (by simpa only [Complex.normSq_eq_conj_mul_self] using hconj)

/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2483–2494.
For all positive `width` and `height`, diagonal expectation values in the labelled-multigraph
classical-model PEPS equal the Gibbs averages $\sum_\sigma O(\sigma) e^{-\beta H(\sigma)} / Z$. -/
theorem expectation_labelledTorusStateCoeff_classical (β : ℝ) (h : Fin q → Fin q → ℝ)
    (O : (TorusVertex width height → Fin q) → ℂ) :
    (∑ σ : TorusVertex width height → Fin q,
          conj (labelledTorusStateCoeff (classicalSiteTensor β h) σ) * O σ *
            labelledTorusStateCoeff (classicalSiteTensor β h) σ) /
        ∑ σ : TorusVertex width height → Fin q,
          conj (labelledTorusStateCoeff (classicalSiteTensor β h) σ) *
            labelledTorusStateCoeff (classicalSiteTensor β h) σ =
      (∑ σ : TorusVertex width height → Fin q,
          O σ * (Real.exp (-(β * classicalEnergy h σ)) : ℂ)) /
        ∑ σ : TorusVertex width height → Fin q, (Real.exp (-(β * classicalEnergy h σ)) : ℂ) := by
  have hconj : ∀ σ : TorusVertex width height → Fin q,
      conj (labelledTorusStateCoeff (width := width) (height := height)
          (classicalSiteTensor β h) σ) *
          labelledTorusStateCoeff (width := width) (height := height)
            (classicalSiteTensor β h) σ =
        (Real.exp (-(β * classicalEnergy h σ)) : ℂ) := fun σ => by
    rw [← Complex.normSq_eq_conj_mul_self, normSq_labelledTorusStateCoeff_classical]
  congr 1
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_right_comm, hconj σ, mul_comm]
  · exact Finset.sum_congr rfl fun σ _ => hconj σ

/-- For `width, height ≥ 3`, the labelled-multigraph classical PEPS agrees with `classicalPEPS`. -/
theorem labelledTorusStateCoeff_classical_eq_stateCoeff
    [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (2 < height)]
    (β : ℝ) (h : Fin q → Fin q → ℝ) (σ : TorusVertex width height → Fin q) :
    labelledTorusStateCoeff (classicalSiteTensor β h) σ =
      stateCoeff (classicalPEPS width height β h) σ :=
  labelledTorusStateCoeff_eq_stateCoeff_torusSiteTensor (classicalSiteTensor β h) σ

end ClassicalModel

end PEPS
end TNLean
