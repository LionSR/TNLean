/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import QICLean.Analysis.ClusterExpansion.Factorization
public import QICLean.ManyBody.Sites.Lattice.Chain
public import TNLean.MPS.Operator.Defs
public import QICLean.Algebra.Combinatorics.PathGraphConnected
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
import QICLean.ManyBody.Hamiltonian.ClusterExpansion.NearestNeighbor
import TNLean.MPS.Tensor.VaryingBond.OpenMPSRank
import QICLean.ManyBody.Hamiltonian.ClusterExpansion.Factorization

/-!
# Connected-component segment factorization and local segment MPOs

This file establishes the first two ingredients of the explicit signaling MPO proof of
Theorem `thm:cluster` in Arad, Landau, Vazirani and Vidick (ALVV), arXiv:1602.08828v2,
proof lines 1971–2076:

1. **Disjoint-segment factorization (`eq:rho-expansion`, lines 2004–2008):** for the
   nearest-neighbour interaction-label truncation on `N + 1` sites with cutoff `r`, connected
   clusters of `1 ≤ m < r` consecutive bond labels correspond bijectively to contiguous physical
   segments `I` of width `2 ≤ ℓ = m + 1 ≤ r`, and non-adjacency of label clusters is equivalent
   to disjointness of their physical segments. Hence the truncated expansion equals the sum over
   pairwise disjoint families of segments of the commuting product of their connected-component
   operators `ρ_I`, together with its prefix recurrence `clusterPrefixSegmentSum_succ`.
2. **Local open-boundary segment MPOs (lines 2012–2034 and 2068–2074):** each reduced segment
   operator on `2 ≤ ℓ ≤ r` sites has operator Schmidt rank at most `q ^ r` across every cut and
   therefore admits a site-dependent MPO tensor of virtual dimension `q ^ r` satisfying ALVV's
   left- and right-boundary vanishing conventions.

**Local fix (interaction-label cutoff):** this development targets the interaction-label
truncation `ClusterExpansion.truncatedExp (SimpleGraph.pathGraph N) (fun C ↦ r ≤ C.card) h β`,
not the source's minimal physical-support selector; see
`docs/paper-gaps/alvv16_cluster_approximation.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.ClusterSegment`: a contiguous physical segment of width `2 ≤ ℓ ≤ r` on
  `N + 1` sites.
* `TNLean.MPS.AreaLaw.IsDisjointSegmentFamily`: pairwise disjointness of segment site supports.
* `TNLean.MPS.AreaLaw.clusterSegmentOp`: the connected-component operator `ρ_I`.
* `TNLean.MPS.AreaLaw.clusterSegmentReducedOp`: the reduced operator of `ρ_I` on `Fin I.width`.
* `TNLean.MPS.AreaLaw.clusterSegmentMPOTensor`: an open-boundary MPO tensor of bond `q ^ r` for
  `ρ_I` satisfying ALVV's endpoint conventions.
* `TNLean.MPS.AreaLaw.clusterPrefixSegmentSum`: prefix sum over disjoint segments in `[0, m)`.

## Main results

* `TNLean.MPS.AreaLaw.truncatedExp_nearestNeighbor_eq_sum_noncommProd_segments`: the
  disjoint-segment factorization `eq:rho-expansion`.
* `TNLean.MPS.AreaLaw.noncommProd_clusterSegmentOp_apply`: entrywise evaluation of a commuting
  product of segment operators on pairwise disjoint segments.
* `TNLean.MPS.AreaLaw.clusterPrefixSegmentSum_succ`: prefix recurrence used by the signaling
  automaton.
* `TNLean.MPS.AreaLaw.exists_segmentMPOTensor`: existence of a local open-boundary MPO of bond
  `q ^ r` for any operator on `1 ≤ s ≤ r` sites.
-/

@[expose] public section

open Finset Matrix SimpleGraph ClusterExpansion
open scoped Function
open ManyBody (interval mem_interval chainBond chainWindow placeAlong)

namespace TNLean.MPS.AreaLaw

/-! ## Physical segments and `eq:rho-expansion` -/

section Segments

/-- A contiguous physical segment `I(ℓ, b) = {b, …, b + ℓ - 1}` of width `2 ≤ ℓ ≤ r` on a chain
of `N + 1` sites, corresponding to the nonempty connected interval of `ℓ - 1 < r` bond labels
`{b, …, b + ℓ - 2}`. ALVV, arXiv:1602.08828v2, proof of `thm:cluster`, lines 1979–2008 and
2074–2076. -/
@[ext]
structure ClusterSegment (N r : ℕ) where
  /-- Leftmost physical site of the segment (0-indexed). -/
  start : ℕ
  /-- Number of physical sites in the segment (`2 ≤ width ≤ r`). -/
  width : ℕ
  two_le_width : 2 ≤ width
  width_le : width ≤ r
  end_le : start + width ≤ N + 1
  deriving DecidableEq

namespace ClusterSegment

variable {N r : ℕ}

instance : Fintype (ClusterSegment N r) :=
  Fintype.ofEquiv
    { p : Fin (N + 1) × Fin (r + 1) // 2 ≤ p.2.val ∧ p.1.val + p.2.val ≤ N + 1 }
    { toFun := fun p ↦ ⟨p.val.1.val, p.val.2.val, p.property.1, Nat.le_of_lt_succ p.val.2.isLt,
      p.property.2⟩
      invFun := fun I ↦
        ⟨(⟨I.start, by have := I.two_le_width; have := I.end_le; omega⟩,
          ⟨I.width, Nat.lt_succ_of_le I.width_le⟩), I.two_le_width, I.end_le⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }

/-- The site-window embedding `Fin I.width ↪ Fin (N + 1)` of a segment. -/
def window (I : ClusterSegment N r) : Fin I.width ↪ Fin (N + 1) :=
  chainWindow I.start I.end_le

/-- The set of physical sites covered by the segment `I`. -/
def sites (I : ClusterSegment N r) : Finset (Fin (N + 1)) :=
  interval (N + 1) I.start (I.start + I.width)

/-- The set of nearest-neighbour bond labels belonging to the segment `I`. -/
def labels (I : ClusterSegment N r) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N ↦ I.start ≤ i.val ∧ i.val + 1 < I.start + I.width)

theorem mem_sites {I : ClusterSegment N r} {v : Fin (N + 1)} :
    v ∈ I.sites ↔ I.start ≤ v.val ∧ v.val < I.start + I.width :=
  mem_interval

theorem mem_labels {I : ClusterSegment N r} {i : Fin N} :
    i ∈ I.labels ↔ I.start ≤ i.val ∧ i.val + 1 < I.start + I.width := by
  simp [labels]

theorem map_window (I : ClusterSegment N r) : Finset.univ.map I.window = I.sites :=
  ManyBody.map_chainWindow I.start I.end_le

theorem biUnion_chainBond_labels (I : ClusterSegment N r) :
    I.labels.biUnion (chainBond N) = I.sites := by
  ext v
  simp only [Finset.mem_biUnion, mem_labels, chainBond, Finset.mem_insert,
    Finset.mem_singleton, mem_sites]
  constructor
  · rintro ⟨i, ⟨hi1, hi2⟩, rfl | rfl⟩ <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  · rintro ⟨hv1, hv2⟩
    have hw := I.two_le_width
    have he := I.end_le
    by_cases hlast : v.val + 1 < I.start + I.width
    · refine ⟨⟨v.val, by omega⟩, ⟨hv1, hlast⟩, Or.inl (Fin.ext rfl)⟩
    · refine ⟨⟨v.val - 1, by omega⟩, ⟨?_, ?_⟩,
        Or.inr (Fin.ext (by simp only [Fin.val_succ]; omega))⟩ <;> (dsimp only; omega)

theorem labels_connected (I : ClusterSegment N r) :
    ((pathGraph N).induce (I.labels : Set (Fin N))).Connected := by
  have hw := I.two_le_width
  have he := I.end_le
  refine pathGraph_connected_of_ordConnected ⟨fun a ha b hb k hk ↦ ?_⟩
    ⟨⟨I.start, by omega⟩, mem_labels.mpr ⟨le_rfl, by dsimp only; omega⟩⟩
  rw [Finset.mem_coe, mem_labels] at ha hb ⊢
  have h1 : a.val ≤ k.val := hk.1
  have h2 : k.val ≤ b.val := hk.2
  omega

theorem card_labels_lt (I : ClusterSegment N r) : I.labels.card < r := by
  have hw := I.two_le_width
  have hwr := I.width_le
  have he := I.end_le
  let lo : Fin N := ⟨I.start, by omega⟩
  let hi : Fin N := ⟨I.start + I.width - 2, by omega⟩
  have heq : I.labels = Finset.Icc lo hi := by
    ext i
    simp only [mem_labels, Finset.mem_Icc, Fin.le_def, lo, hi]
    omega
  rw [heq, Fin.card_Icc]
  dsimp only [lo, hi]
  omega

theorem sites_injective : Function.Injective (sites (N := N) (r := r)) := by
  intro I J hIJ
  have hI : I.sites.Nonempty :=
    ⟨⟨I.start, by have := I.two_le_width; have := I.end_le; omega⟩,
      mem_sites.mpr ⟨le_rfl, by dsimp only; have := I.two_le_width; omega⟩⟩
  have hmin : ∀ K : ClusterSegment N r, ∀ hK : K.sites.Nonempty, (K.sites.min' hK).val = K.start :=
    fun K hK ↦ le_antisymm
      (K.sites.min'_le ⟨K.start, by have := K.two_le_width; have := K.end_le; omega⟩
        (mem_sites.mpr ⟨le_rfl, by dsimp only; have := K.two_le_width; omega⟩))
      (mem_sites.mp (K.sites.min'_mem hK)).1
  have hcard : ∀ K : ClusterSegment N r, K.sites.card = K.width := fun K ↦ by
    rw [← K.map_window, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact ClusterSegment.ext
    (by rw [← hmin I hI, ← hmin J (hIJ ▸ hI)]; simp [hIJ])
    (by rw [← hcard I, ← hcard J, hIJ])

theorem labels_injective : Function.Injective (labels (N := N) (r := r)) := by
  intro I J hIJ
  apply sites_injective
  rw [← I.biUnion_chainBond_labels, ← J.biUnion_chainBond_labels, hIJ]

theorem disjoint_labels_and_not_adj_of_disjoint_sites {I J : ClusterSegment N r}
    (h : Disjoint I.sites J.sites) :
    Disjoint I.labels J.labels ∧
      ∀ i ∈ I.labels, ∀ j ∈ J.labels, ¬ (pathGraph N).Adj i j := by
  have hsub : ∀ K : ClusterSegment N r, ∀ i ∈ K.labels,
      i.castSucc ∈ K.sites ∧ i.succ ∈ K.sites := fun K i hi ↦ by
    have hmem : chainBond N i ⊆ K.sites :=
      K.biUnion_chainBond_labels ▸ Finset.subset_biUnion_of_mem (chainBond N) hi
    exact ⟨hmem (by simp [chainBond]), hmem (by simp [chainBond])⟩
  refine ⟨Finset.disjoint_left.mpr fun i hiI hiJ ↦
    Finset.disjoint_left.mp h (hsub I i hiI).1 (hsub J i hiJ).1, fun i hiI j hiJ hadj ↦ ?_⟩
  rcases pathGraph_adj.mp hadj with hij | hji
  · exact Finset.disjoint_left.mp h (hsub I i hiI).2
      ((Fin.ext (by simp [hij]) : i.succ = j.castSucc) ▸ (hsub J j hiJ).1)
  · exact Finset.disjoint_left.mp h
      ((Fin.ext (by simp [hji]) : j.succ = i.castSucc) ▸ (hsub I i hiI).1) (hsub J j hiJ).2

/-- Construct the physical segment corresponding to a nonempty connected label cluster of size
strictly less than `r`. -/
def ofLabelCluster {C : Finset (Fin N)}
    (hC : ((pathGraph N).induce (C : Set (Fin N))).Connected) (hcard : C.card < r) :
    ClusterSegment N r :=
  have hne : C.Nonempty := by obtain ⟨x⟩ := hC.nonempty; exact ⟨x.val, x.property⟩
  have hlen : C.card = (C.max' hne).val + 1 - (C.min' hne).val :=
    (congrArg Finset.card
      (eq_Icc_of_ordConnected (ordConnected_of_pathGraph_connected hC) hne)).trans
      (Fin.card_Icc _ _)
  have hle : (C.min' hne).val ≤ (C.max' hne).val := C.min'_le _ (C.max'_mem hne)
  have hpos : 0 < C.card := Finset.card_pos.mpr hne
  { start := (C.min' hne).val
    width := C.card + 1
    two_le_width := by omega
    width_le := Nat.succ_le_of_lt hcard
    end_le := by have hmax := (C.max' hne).isLt; omega }

theorem labels_ofLabelCluster {C : Finset (Fin N)}
    (hC : ((pathGraph N).induce (C : Set (Fin N))).Connected) (hcard : C.card < r) :
    (ofLabelCluster hC hcard).labels = C := by
  have hne : C.Nonempty := by obtain ⟨x⟩ := hC.nonempty; exact ⟨x.val, x.property⟩
  have hIcc := eq_Icc_of_ordConnected (ordConnected_of_pathGraph_connected hC) hne
  have hlen : C.card = (C.max' hne).val + 1 - (C.min' hne).val :=
    (congrArg Finset.card hIcc).trans (Fin.card_Icc _ _)
  have hle : (C.min' hne).val ≤ (C.max' hne).val := C.min'_le _ (C.max'_mem hne)
  ext i
  rw [mem_labels]
  conv_rhs => rw [hIcc]
  rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
  dsimp only [ofLabelCluster]
  omega

end ClusterSegment

/-- A collection of physical segments whose site supports are pairwise disjoint.
ALVV, arXiv:1602.08828v2, proof of `thm:cluster`, lines 1979–2008. -/
def IsDisjointSegmentFamily {N r : ℕ} (F : Finset (ClusterSegment N r)) : Prop :=
  (F : Set (ClusterSegment N r)).Pairwise fun I J ↦ Disjoint I.sites J.sites

instance {N r : ℕ} : DecidablePred (IsDisjointSegmentFamily (N := N) (r := r)) := by
  intro F
  unfold IsDisjointSegmentFamily
  infer_instance

/-- The connected-component operator `ρ_I` associated with a physical segment `I`
(equivalently its connected label interval `I.labels`).
ALVV, arXiv:1602.08828v2, `eq:rho-expansion`, lines 1998–2008. -/
noncomputable def clusterSegmentOp {N q r : ℕ}
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (I : ClusterSegment N r) (β : ℝ) :
    Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
  clusterOp h I.labels β

/-- Segment operators on pairwise disjoint physical segments commute. -/
theorem pairwise_commute_clusterSegmentOp {N q r : ℕ}
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    {F : Finset (ClusterSegment N r)} (hF : IsDisjointSegmentFamily F) (β : ℝ) :
    (F : Set (ClusterSegment N r)).Pairwise (Commute on fun I ↦ clusterSegmentOp h I β) := by
  have hcomm := ManyBody.ClusterExpansion.commute_nearestNeighbor_of_not_adj
    (⟨h, hs⟩ : ManyBody.Interaction (fun _ ↦ Fin q) (chainBond N))
  exact hF.mono' fun I J hIJ ↦ by
    have hlab := ClusterSegment.disjoint_labels_and_not_adj_of_disjoint_sites hIJ
    exact commute_clusterOp h hlab.1 (fun i hi j hj ↦ hcomm i j (hlab.2 i hi j hj)) β

private theorem noncommProd_clusterSegmentOp_eq_clusterOp_biUnion {N q r : ℕ}
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (F : Finset (ClusterSegment N r)) (hF : IsDisjointSegmentFamily F) (β : ℝ) :
    F.noncommProd (fun I ↦ clusterSegmentOp h I β)
        (pairwise_commute_clusterSegmentOp h hs hF β) =
      clusterOp h (F.biUnion ClusterSegment.labels) β := by
  have hcomm := ManyBody.ClusterExpansion.commute_nearestNeighbor_of_not_adj
    (⟨h, hs⟩ : ManyBody.Interaction (fun _ ↦ Fin q) (chainBond N))
  induction F using Finset.induction_on with
  | empty => simp
  | insert I F hI ih =>
    have hF' : IsDisjointSegmentFamily F :=
      hF.mono (Finset.coe_subset.mpr (Finset.subset_insert I F))
    have hIF : ∀ J ∈ F, Disjoint I.labels J.labels ∧
        ∀ i ∈ I.labels, ∀ j ∈ J.labels, ¬ (pathGraph N).Adj i j := fun J hJ ↦
      ClusterSegment.disjoint_labels_and_not_adj_of_disjoint_sites
        (hF (Finset.mem_insert_self I F) (Finset.mem_insert_of_mem hJ) (fun heq ↦ hI (heq ▸ hJ)))
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hI, ih hF', Finset.biUnion_insert,
      clusterSegmentOp, clusterOp_union h
        ((Finset.disjoint_biUnion_right I.labels F ClusterSegment.labels).mpr
          fun J hJ ↦ (hIF J hJ).1)]
    intro i hi j hj
    obtain ⟨J, hJ, hjJ⟩ := Finset.mem_biUnion.mp hj
    exact hcomm i j ((hIF J hJ).2 i hi j hjJ)

private theorem clusters_biUnion_labels_of_disjoint {N r : ℕ}
    {F : Finset (ClusterSegment N r)} (hF : IsDisjointSegmentFamily F) :
    clusters (pathGraph N) (F.biUnion ClusterSegment.labels) =
      F.image ClusterSegment.labels := by
  have hisCluster : ∀ I ∈ F,
      IsCluster (pathGraph N) (F.biUnion ClusterSegment.labels) I.labels := fun I hI ↦ by
    refine ⟨Finset.subset_biUnion_of_mem ClusterSegment.labels hI, I.labels_connected,
      Finset.disjoint_left.mpr fun j hjU hjB ↦ ?_⟩
    obtain ⟨J, hJ, hjJ⟩ := Finset.mem_biUnion.mp hjU
    obtain ⟨hjI, i, hiI, hji⟩ := (mem_boundary (pathGraph N)).mp hjB
    exact (ClusterSegment.disjoint_labels_and_not_adj_of_disjoint_sites
      (hF hI hJ (fun heq ↦ hjI (heq ▸ hjJ)))).2 i hiI j hjJ hji.symm
  ext C
  rw [mem_clusters, Finset.mem_image]
  constructor
  · intro hC
    obtain ⟨x⟩ := hC.2.1.nonempty
    obtain ⟨I, hI, hxI⟩ := Finset.mem_biUnion.mp (hC.1 x.property)
    exact ⟨I, hI, eq_of_isCluster_of_inter_nonempty (pathGraph N)
      (hisCluster I hI) hC ⟨x.val, Finset.mem_inter.mpr ⟨hxI, x.property⟩⟩⟩
  · rintro ⟨I, hI, rfl⟩
    exact hisCluster I hI

private theorem disjoint_sites_of_disjoint_and_not_adj_labels {N r : ℕ}
    {I J : ClusterSegment N r} (hdisj : Disjoint I.labels J.labels)
    (hnadj : ∀ i ∈ I.labels, ∀ j ∈ J.labels, ¬ (pathGraph N).Adj i j) :
    Disjoint I.sites J.sites := by
  rw [← I.biUnion_chainBond_labels, ← J.biUnion_chainBond_labels]
  refine Finset.disjoint_left.mpr fun v hvI hvJ ↦ ?_
  obtain ⟨i, hiI, hvi⟩ := Finset.mem_biUnion.mp hvI
  obtain ⟨j, hjJ, hvj⟩ := Finset.mem_biUnion.mp hvJ
  have hij : i ≠ j := fun heq ↦ Finset.disjoint_left.mp hdisj hiI (heq ▸ hjJ)
  simp only [chainBond, Finset.mem_insert, Finset.mem_singleton] at hvi hvj
  rcases hvi with rfl | rfl <;> rcases hvj with hv | hv
  · exact hij (Fin.ext (by simpa [Fin.ext_iff] using hv))
  · exact hnadj i hiI j hjJ (pathGraph_adj.mpr (Or.inr (by simpa [Fin.ext_iff] using hv.symm)))
  · exact hnadj i hiI j hjJ (pathGraph_adj.mpr (Or.inl (by simpa [Fin.ext_iff] using hv)))
  · exact hij (Fin.ext (by simpa [Fin.ext_iff] using hv))

open Classical in
/-- **Disjoint-segment factorization (`eq:rho-expansion`).**
The nearest-neighbour interaction-label cluster truncation equals the sum over all families of
pairwise disjoint physical segments of width `2 ≤ ℓ ≤ r` of the commuting product of their
connected-component operators `ρ_I`.
ALVV, arXiv:1602.08828v2, proof of `thm:cluster`, `eq:rho-expansion`, lines 2004–2008. -/
theorem truncatedExp_nearestNeighbor_eq_sum_noncommProd_segments {N q r : ℕ}
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) :
    truncatedExp (pathGraph N) (fun C ↦ r ≤ C.card) h β =
      ∑ F : { F : Finset (ClusterSegment N r) // IsDisjointSegmentFamily F },
        F.val.noncommProd (fun I ↦ clusterSegmentOp h I β)
          (pairwise_commute_clusterSegmentOp h hs F.property β) := by
  classical
  rw [truncatedExp_eq_sum_clusterOp]
  symm
  let segsOf (A : Finset (Fin N)) : Finset (ClusterSegment N r) :=
    Finset.univ.filter fun I ↦ I.labels ∈ clusters (pathGraph N) A
  have hsegsDisj : ∀ A, IsDisjointSegmentFamily (segsOf A) := fun A I hI J hJ hne ↦ by
    have hpair := pairwise_clusters (pathGraph N) A (Finset.mem_filter.mp hI).2
      (Finset.mem_filter.mp hJ).2 (fun heq ↦ hne (ClusterSegment.labels_injective heq))
    exact disjoint_sites_of_disjoint_and_not_adj_labels hpair.1 hpair.2
  refine Finset.sum_nbij' (fun F ↦ F.val.biUnion ClusterSegment.labels)
    (fun A ↦ ⟨segsOf A, hsegsDisj A⟩) ?_ ?_ ?_ ?_ ?_
  · intro F _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C hC ↦ ?_⟩
    have hCmem : C ∈ F.val.image ClusterSegment.labels :=
      clusters_biUnion_labels_of_disjoint F.property ▸ (mem_clusters (pathGraph N)).mpr hC
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hCmem
    exact not_le.mpr I.card_labels_lt
  · intro _ _; exact Finset.mem_univ _
  · intro F _
    apply Subtype.ext
    ext I
    simp only [segsOf, Finset.mem_filter, Finset.mem_univ, true_and,
      clusters_biUnion_labels_of_disjoint F.property, Finset.mem_image]
    exact ⟨fun ⟨J, hJ, hJI⟩ ↦ ClusterSegment.labels_injective hJI ▸ hJ, fun hI ↦ ⟨I, hI, rfl⟩⟩
  · intro A hA
    have hgood := (Finset.mem_filter.mp hA).2
    have himg : (segsOf A).image ClusterSegment.labels = clusters (pathGraph N) A := by
      ext C
      simp only [segsOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hI, hEq⟩ ↦ hEq ▸ hI, fun hC ↦ ?_⟩
      have hCl := (mem_clusters (pathGraph N)).mp hC
      have hlt : C.card < r := not_le.mp (hgood C hCl)
      refine ⟨ClusterSegment.ofLabelCluster hCl.2.1 hlt, ?_,
        ClusterSegment.labels_ofLabelCluster hCl.2.1 hlt⟩
      rwa [ClusterSegment.labels_ofLabelCluster hCl.2.1 hlt]
    have hbi : (segsOf A).biUnion ClusterSegment.labels =
        ((segsOf A).image ClusterSegment.labels).biUnion id := by ext i; simp
    rw [hbi, himg, biUnion_clusters (pathGraph N) A]
  · intro F _
    exact noncommProd_clusterSegmentOp_eq_clusterOp_biUnion h hs F.val F.property β

/-- A cluster-segment operator is supported on the window of the segment, so it is the placement of
an operator on that window. -/
theorem exists_placeAlong_eq_clusterSegmentOp {N q r : ℕ}
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (I : ClusterSegment N r) (β : ℝ) :
    ∃ K : Matrix (Fin I.width → Fin q) (Fin I.width → Fin q) ℂ,
      placeAlong (X := fun _ ↦ Fin q) I.window K = clusterSegmentOp h I β := by
  obtain ⟨K, hK⟩ := ManyBody.exists_eq_placeAlong_of_mem_supportedOperators
    (X := fun _ ↦ Fin q) (A := clusterSegmentOp h I β) I.window (by
    rw [I.map_window, ← I.biUnion_chainBond_labels]
    exact ManyBody.ClusterExpansion.clusterOp_mem_supportedOperators
      (⟨h, hs⟩ : ManyBody.Interaction (fun _ ↦ Fin q) (chainBond N)) I.labels β)
  exact ⟨K, hK.symm⟩

/-- The reduced operator on `Fin I.width → Fin q` whose placement along `I.window` equals
`clusterSegmentOp h I β`. ALVV, arXiv:1602.08828v2, `eq:rho-expansion`, lines 1998–2008. -/
noncomputable def clusterSegmentReducedOp {N q r : ℕ}
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (I : ClusterSegment N r) (β : ℝ) :
    Matrix (Fin I.width → Fin q) (Fin I.width → Fin q) ℂ :=
  (exists_placeAlong_eq_clusterSegmentOp h hs I β).choose

theorem placeAlong_clusterSegmentReducedOp {N q r : ℕ}
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (I : ClusterSegment N r) (β : ℝ) :
    placeAlong (X := fun _ ↦ Fin q) I.window (clusterSegmentReducedOp h hs I β) =
      clusterSegmentOp h I β :=
  (exists_placeAlong_eq_clusterSegmentOp h hs I β).choose_spec

/-- Entrywise evaluation of the commuting product of segment operators on pairwise disjoint
physical segments: it acts as the identity outside `⋃_{I ∈ F} I.sites` and as the product of
the reduced segment operators on each `I ∈ F`. -/
theorem noncommProd_clusterSegmentOp_apply {N q r : ℕ}
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (F : Finset (ClusterSegment N r)) (hF : IsDisjointSegmentFamily F) (β : ℝ)
    (σ τ : Fin (N + 1) → Fin q) :
    (F.noncommProd (fun I ↦ clusterSegmentOp h I β)
        (pairwise_commute_clusterSegmentOp h hs hF β)) σ τ =
      if ∀ v : Fin (N + 1), v ∉ F.biUnion ClusterSegment.sites → σ v = τ v then
        ∏ I ∈ F, clusterSegmentReducedOp h hs I β (σ ∘ I.window) (τ ∘ I.window)
      else 0 := by
  classical
  have hcomm := ManyBody.ClusterExpansion.commute_nearestNeighbor_of_not_adj
    (⟨h, hs⟩ : ManyBody.Interaction (fun _ ↦ Fin q) (chainBond N))
  induction F using Finset.induction_on generalizing τ with
  | empty =>
    simp only [Finset.noncommProd_empty, Matrix.one_apply, Finset.biUnion_empty,
      Finset.notMem_empty, not_false_eq_true, forall_const, Finset.prod_empty]
    exact if_congr ⟨fun h v ↦ congrFun h v, fun h ↦ funext h⟩ rfl rfl
  | insert I F hI ih =>
    have hF' : IsDisjointSegmentFamily F :=
      hF.mono (Finset.coe_subset.mpr (Finset.subset_insert I F))
    have hdisjSites : Disjoint I.sites (F.biUnion ClusterSegment.sites) :=
      (Finset.disjoint_biUnion_right I.sites F ClusterSegment.sites).mpr fun J hJ ↦
        hF (Finset.mem_insert_self I F) (Finset.mem_insert_of_mem hJ) (fun heq ↦ hI (heq ▸ hJ))
    have hcommIY : Commute (clusterSegmentOp h I β)
        (F.noncommProd (fun J ↦ clusterSegmentOp h J β)
          (pairwise_commute_clusterSegmentOp h hs hF' β)) := by
      rw [noncommProd_clusterSegmentOp_eq_clusterOp_biUnion h hs F hF' β, clusterSegmentOp]
      have hlab : ∀ J ∈ F, Disjoint I.labels J.labels ∧
          ∀ i ∈ I.labels, ∀ j ∈ J.labels, ¬ (pathGraph N).Adj i j := fun J hJ ↦
        ClusterSegment.disjoint_labels_and_not_adj_of_disjoint_sites
          (hF (Finset.mem_insert_self I F) (Finset.mem_insert_of_mem hJ)
            (fun heq ↦ hI (heq ▸ hJ)))
      refine commute_clusterOp h
        ((Finset.disjoint_biUnion_right I.labels F ClusterSegment.labels).mpr
          fun J hJ ↦ (hlab J hJ).1) ?_ β
      intro i hi j hj
      obtain ⟨J, hJ, hjJ⟩ := Finset.mem_biUnion.mp hj
      exact hcomm i j ((hlab J hJ).2 i hi j hjJ)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hI, hcommIY.eq,
      ← placeAlong_clusterSegmentReducedOp h hs I β,
      ManyBody.mul_placeAlong_apply I.window, Finset.biUnion_insert, Finset.prod_insert hI]
    simp_rw [ih hF']
    have hmemW : ∀ u : Fin I.width, I.window u ∉ F.biUnion ClusterSegment.sites := fun u ↦
      Finset.disjoint_left.mp hdisjSites
        (I.map_window ▸ Finset.mem_map_of_mem I.window (mem_univ u))
    have hnotW : ∀ v : Fin (N + 1), v ∉ I.sites → ¬ ∃ u, I.window u = v := fun v hv ⟨u, hu⟩ ↦
      hv (I.map_window ▸ Finset.mem_map.mpr ⟨u, mem_univ u, hu⟩)
    by_cases hout : ∀ v : Fin (N + 1), v ∉ I.sites ∪ F.biUnion ClusterSegment.sites → σ v = τ v
    · rw [ite_eq_left hout, Finset.sum_eq_single (σ ∘ I.window)]
      · have hcond : ∀ v : Fin (N + 1), v ∉ F.biUnion ClusterSegment.sites →
            σ v = Function.extend I.window (σ ∘ I.window) τ v := fun v hv ↦ by
          by_cases hvI : v ∈ I.sites
          · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (I.map_window.symm ▸ hvI)
            rw [I.window.injective.extend_apply]; rfl
          · rw [Function.extend_apply' _ _ _ (hnotW v hvI)]
            exact hout v (fun hmem ↦ (Finset.mem_union.mp hmem).elim hvI hv)
        rw [ite_eq_left hcond, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun J hJ ↦ congrArg (clusterSegmentReducedOp h hs J β _) ?_
        funext u
        have hJu : J.window u ∉ I.sites := Finset.disjoint_right.mp hdisjSites
          (Finset.mem_biUnion.mpr ⟨J, hJ,
            J.map_window ▸ Finset.mem_map_of_mem J.window (mem_univ u)⟩)
        exact Function.extend_apply' _ _ _ (hnotW (J.window u) hJu)
      · intro a _ ha
        rw [ite_eq_right fun hcond ↦ ha (funext fun u ↦ by
          have h1 := hcond (I.window u) (hmemW u)
          rw [I.window.injective.extend_apply] at h1
          exact h1.symm), zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hout]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [ite_eq_right fun hcond ↦ hout fun v hv ↦ by
        have hvI : v ∉ I.sites := fun hm ↦ hv (Finset.mem_union_left _ hm)
        have h1 := hcond v (fun hm ↦ hv (Finset.mem_union_right _ hm))
        rwa [Function.extend_apply' _ _ _ (hnotW v hvI)] at h1, zero_mul]

/-! ### Prefix segment sum and its recurrence -/

/-- The prefix sum of disjoint segment contributions contained in `[0, m)`. -/
noncomputable def clusterPrefixSegmentSum {N q r : ℕ}
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) (m : ℕ) : ℂ :=
  ∑ F : Finset (ClusterSegment N r) with
      IsDisjointSegmentFamily F ∧ ∀ I ∈ F, I.start + I.width ≤ m,
    if ∀ v : Fin (N + 1), v.val < m → v ∉ F.biUnion ClusterSegment.sites → σ v = τ v then
      ∏ I ∈ F, clusterSegmentReducedOp h hs I β (σ ∘ I.window) (τ ∘ I.window)
    else 0

theorem clusterPrefixSegmentSum_zero {N q r : ℕ}
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) :
    clusterPrefixSegmentSum (r := r) h hs β σ τ 0 = 1 := by
  unfold clusterPrefixSegmentSum
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro F hF hne
    obtain ⟨I, hI⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have := (Finset.mem_filter.mp hF).2.2 I hI
    have := I.two_le_width
    omega
  · intro hmem
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [IsDisjointSegmentFamily],
      fun _ hI ↦ absurd hI (Finset.notMem_empty _)⟩) hmem

/-- Families of disjoint segments below `m + 1` that leave site `m` empty are the families below
`m`. -/
private theorem filter_site_empty_segmentFamilies {N r m : ℕ} (hm : m < N + 1) :
    let S (k : ℕ) : Finset (Finset (ClusterSegment N r)) :=
      Finset.univ.filter fun F ↦ IsDisjointSegmentFamily F ∧ ∀ I ∈ F, I.start + I.width ≤ k
    (S (m + 1)).filter (fun F ↦ (⟨m, hm⟩ : Fin (N + 1)) ∉ F.biUnion ClusterSegment.sites) =
      S m := by
  intro S
  ext F
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, not_exists,
    not_and, ClusterSegment.mem_sites]
  refine ⟨fun ⟨⟨hF, hle⟩, hnot⟩ ↦ ⟨hF, fun I hI ↦ ?_⟩,
    fun ⟨hF, hle⟩ ↦ ⟨⟨hF, fun I hI ↦ Nat.le_succ_of_le (hle I hI)⟩, fun I hI hmem ↦ ?_⟩⟩
  · have := hle I hI; have := I.two_le_width; have := hnot I hI; omega
  · have := hle I hI; omega

/-- **Prefix recurrence for the disjoint-segment expansion.** Extending the prefix from `[0, m)`
to `[0, m + 1)` splits into configurations where site `m` is empty (`δ_{σ m, τ m}` times the
prefix at `m`) and those where a segment of width `2 ≤ ℓ ≤ min(r, m + 1)` ends at site `m`. -/
theorem clusterPrefixSegmentSum_succ {N q r : ℕ}
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) {m : ℕ} (hm : m < N + 1) :
    clusterPrefixSegmentSum (r := r) h hs β σ τ (m + 1) =
      (if σ ⟨m, hm⟩ = τ ⟨m, hm⟩ then clusterPrefixSegmentSum (r := r) h hs β σ τ m else 0) +
      ∑ ℓ ∈ Finset.Icc 2 r,
        if hℓ : 2 ≤ ℓ ∧ ℓ ≤ r ∧ ℓ ≤ m + 1 then
          let I : ClusterSegment N r := ⟨m + 1 - ℓ, ℓ, hℓ.1, hℓ.2.1, by omega⟩
          clusterPrefixSegmentSum (r := r) h hs β σ τ (m + 1 - ℓ) *
            clusterSegmentReducedOp h hs I β (σ ∘ I.window) (τ ∘ I.window)
        else 0 := by
  classical
  let v₀ : Fin (N + 1) := ⟨m, hm⟩
  let S (k : ℕ) : Finset (Finset (ClusterSegment N r)) :=
    Finset.univ.filter fun F ↦ IsDisjointSegmentFamily F ∧ ∀ I ∈ F, I.start + I.width ≤ k
  let term (k : ℕ) (F : Finset (ClusterSegment N r)) : ℂ :=
    if ∀ v : Fin (N + 1), v.val < k → v ∉ F.biUnion ClusterSegment.sites → σ v = τ v then
      ∏ I ∈ F, clusterSegmentReducedOp h hs I β (σ ∘ I.window) (τ ∘ I.window)
    else 0
  have hnotMemSm : ∀ F ∈ S m, v₀ ∉ F.biUnion ClusterSegment.sites := fun F hF hv ↦ by
    obtain ⟨I, hI, hvI⟩ := Finset.mem_biUnion.mp hv
    have := (Finset.mem_filter.mp hF).2.2 I hI
    have := (ClusterSegment.mem_sites.mp hvI).2
    dsimp [v₀] at this; omega
  change ∑ F ∈ S (m + 1), term (m + 1) F = _
  rw [← Finset.sum_filter_add_sum_filter_not (S (m + 1))
    (fun F ↦ v₀ ∉ F.biUnion ClusterSegment.sites)]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hfilt : (S (m + 1)).filter (fun F ↦ v₀ ∉ F.biUnion ClusterSegment.sites) = S m :=
      filter_site_empty_segmentFamilies hm
    rw [hfilt]
    by_cases hστ : σ v₀ = τ v₀
    · rw [ite_eq_left hστ]
      refine Finset.sum_congr rfl fun F _ ↦ if_congr
        ⟨fun h v hv hvn ↦ h v (Nat.lt_succ_of_lt hv) hvn, fun h v hv hvn ↦ ?_⟩ rfl rfl
      by_cases hvm : v.val < m
      · exact h v hvm hvn
      · exact (Fin.ext (by dsimp [v₀]; omega) : v = v₀) ▸ hστ
    · rw [ite_eq_right hστ]
      refine Finset.sum_eq_zero fun F hF ↦ ?_
      dsimp only [term]
      exact ite_eq_right fun hcond ↦ hστ (hcond v₀ (Nat.lt_succ_self m) (hnotMemSm F hF))
  · let segAt (ℓ : ℕ) (hℓ : 2 ≤ ℓ ∧ ℓ ≤ r ∧ ℓ ≤ m + 1) : ClusterSegment N r :=
      ⟨m + 1 - ℓ, ℓ, hℓ.1, hℓ.2.1, by omega⟩
    let L := (Finset.Icc 2 r).filter fun ℓ ↦ ℓ ≤ m + 1
    have hL : (∑ ℓ ∈ Finset.Icc 2 r,
        if hℓ : 2 ≤ ℓ ∧ ℓ ≤ r ∧ ℓ ≤ m + 1 then
          clusterPrefixSegmentSum (r := r) h hs β σ τ (m + 1 - ℓ) *
            clusterSegmentReducedOp h hs (segAt ℓ hℓ) β
              (σ ∘ (segAt ℓ hℓ).window) (τ ∘ (segAt ℓ hℓ).window)
        else 0) =
        ∑ t ∈ L.sigma (fun ℓ ↦ S (m + 1 - ℓ)),
          if hℓ : 2 ≤ t.1 ∧ t.1 ≤ r ∧ t.1 ≤ m + 1 then
            term (m + 1 - t.1) t.2 *
              clusterSegmentReducedOp h hs (segAt t.1 hℓ) β
                (σ ∘ (segAt t.1 hℓ).window) (τ ∘ (segAt t.1 hℓ).window)
          else 0 := by
      have hsig := Finset.sum_sigma' L (fun ℓ ↦ S (m + 1 - ℓ))
        (fun ℓ F' ↦ if hℓ : 2 ≤ ℓ ∧ ℓ ≤ r ∧ ℓ ≤ m + 1 then
          term (m + 1 - ℓ) F' *
            clusterSegmentReducedOp h hs (segAt ℓ hℓ) β
              (σ ∘ (segAt ℓ hℓ).window) (τ ∘ (segAt ℓ hℓ).window)
        else 0)
      rw [← hsig]
      rw [← Finset.sum_subset (Finset.filter_subset (fun ℓ ↦ ℓ ≤ m + 1) (Finset.Icc 2 r))]
      · refine Finset.sum_congr rfl fun ℓ hℓmem ↦ ?_
        have hℓ : 2 ≤ ℓ ∧ ℓ ≤ r ∧ ℓ ≤ m + 1 :=
          ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hℓmem).1).1,
           (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓmem).1).2,
           (Finset.mem_filter.mp hℓmem).2⟩
        rw [dite_eq_left hℓ, clusterPrefixSegmentSum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun F' _ ↦ by rw [dite_eq_left hℓ]
      · intro ℓ hℓmem hnot
        exact dite_eq_right fun h' ↦ hnot (Finset.mem_filter.mpr ⟨hℓmem, h'.2.2⟩)
    rw [hL]
    have hLmem : ∀ {ℓ F'}, Sigma.mk ℓ F' ∈ L.sigma (fun ℓ ↦ S (m + 1 - ℓ)) →
        (2 ≤ ℓ ∧ ℓ ≤ r ∧ ℓ ≤ m + 1) ∧ IsDisjointSegmentFamily F' ∧
          ∀ I ∈ F', I.start + I.width ≤ m + 1 - ℓ := by
      intro ℓ F' ht
      obtain ⟨hℓmem, hF'mem⟩ := Finset.mem_sigma.mp ht
      dsimp only at hℓmem hF'mem
      exact ⟨⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hℓmem).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓmem).1).2, (Finset.mem_filter.mp hℓmem).2⟩,
        (Finset.mem_filter.mp hF'mem).2⟩
    have hEndOf : ∀ {F} (_hF : F ∈ S (m + 1)) {I} (_hIF : I ∈ F) (_hv : v₀ ∈ I.sites),
        I.start + I.width = m + 1 := fun {_} hF {I} hIF hv ↦ by
      have := (Finset.mem_filter.mp hF).2.2 I hIF
      have := (ClusterSegment.mem_sites.mp hv).2
      dsimp [v₀] at this; omega
    symm
    refine Finset.sum_nbij'
      (fun t : (ℓ : ℕ) × Finset (ClusterSegment N r) ↦
        if hℓ : 2 ≤ t.1 ∧ t.1 ≤ r ∧ t.1 ≤ m + 1 then insert (segAt t.1 hℓ) t.2 else ∅)
      (fun F ↦
        if hex : ∃ I ∈ F, v₀ ∈ I.sites then
          Sigma.mk hex.choose.width (F.erase hex.choose)
        else Sigma.mk 0 ∅) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨ℓ, F'⟩ ht
      obtain ⟨hℓ, hF'disj, hF'le⟩ := hLmem ht
      rw [dite_eq_left hℓ]
      have hIdisj : ∀ J ∈ F', Disjoint (segAt ℓ hℓ).sites J.sites := fun J hJ ↦
        Finset.disjoint_left.mpr fun v hvI hvJ ↦ by
          have := (ClusterSegment.mem_sites.mp hvI).1
          have := (ClusterSegment.mem_sites.mp hvJ).2
          have := hF'le J hJ; dsimp [segAt] at *; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · intro I hI J hJ hne
        simp only [Finset.mem_coe, Finset.mem_insert] at hI hJ
        rcases hI with rfl | hI <;> rcases hJ with rfl | hJ
        · exact absurd rfl hne
        · exact hIdisj J hJ
        · exact (hIdisj I hI).symm
        · exact hF'disj hI hJ hne
      · intro J hJ
        rcases Finset.mem_insert.mp hJ with rfl | hJ
        · dsimp [segAt]; omega
        · exact (hF'le J hJ).trans (by omega)
      · rw [not_not]
        exact Finset.mem_biUnion.mpr ⟨segAt ℓ hℓ, Finset.mem_insert_self _ _,
          ClusterSegment.mem_sites.mpr (by dsimp [segAt, v₀]; omega)⟩
    · intro F hF
      have hFmem := Finset.mem_filter.mp hF
      have hF' := (Finset.mem_filter.mp hFmem.1).2
      have hex : ∃ I ∈ F, v₀ ∈ I.sites := Finset.mem_biUnion.mp (not_not.mp hFmem.2)
      rw [dite_eq_left hex]
      set I := hex.choose
      have hIF : I ∈ F := hex.choose_spec.1
      have hIend : I.start + I.width = m + 1 := hEndOf hFmem.1 hIF hex.choose_spec.2
      refine Finset.mem_sigma.mpr ⟨by
        dsimp only
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨I.two_le_width, I.width_le⟩, by omega⟩,
        by
        dsimp only
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hF'.1.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)), fun J hJ ↦ ?_⟩
        have hJF := Finset.mem_of_mem_erase hJ
        have hdisj := hF'.1 hIF hJF (Finset.ne_of_mem_erase hJ).symm
        have hJle := hF'.2 J hJF
        by_contra hgt; push Not at hgt
        have hJlast : ⟨J.start + J.width - 1, by omega⟩ ∈ I.sites ∩ J.sites := by
          rw [Finset.mem_inter, ClusterSegment.mem_sites, ClusterSegment.mem_sites]
          dsimp only; have := J.two_le_width; omega
        exact Finset.notMem_empty _ (Finset.disjoint_iff_inter_eq_empty.mp hdisj ▸ hJlast)⟩
    · rintro ⟨ℓ, F'⟩ ht
      obtain ⟨hℓ, _, hF'le⟩ := hLmem ht
      dsimp only
      rw [dite_eq_left hℓ]
      have hex : ∃ I ∈ insert (segAt ℓ hℓ) F', v₀ ∈ I.sites :=
        ⟨segAt ℓ hℓ, Finset.mem_insert_self _ _,
          ClusterSegment.mem_sites.mpr (by dsimp [segAt, v₀]; omega)⟩
      rw [dite_eq_left hex]
      have hnotMem : segAt ℓ hℓ ∉ F' := fun hmem ↦ by
        have := hF'le _ hmem; dsimp [segAt] at this; omega
      have hchoose : hex.choose = segAt ℓ hℓ := by
        rcases Finset.mem_insert.mp hex.choose_spec.1 with h1 | h2
        · exact h1
        · have := hF'le _ h2; have := (ClusterSegment.mem_sites.mp hex.choose_spec.2).2
          dsimp [v₀] at this; omega
      rw [hchoose, Finset.erase_insert hnotMem]
    · intro F hF
      have hFmem := Finset.mem_filter.mp hF
      have hex : ∃ I ∈ F, v₀ ∈ I.sites := Finset.mem_biUnion.mp (not_not.mp hFmem.2)
      rw [dite_eq_left hex]
      set I := hex.choose
      have hIF : I ∈ F := hex.choose_spec.1
      have hIend : I.start + I.width = m + 1 := hEndOf hFmem.1 hIF hex.choose_spec.2
      have hℓ : 2 ≤ I.width ∧ I.width ≤ r ∧ I.width ≤ m + 1 :=
        ⟨I.two_le_width, I.width_le, by omega⟩
      dsimp only
      have hIeq : segAt I.width hℓ = I := ClusterSegment.ext (by dsimp [segAt]; omega) rfl
      rw [dite_eq_left hℓ, hIeq, Finset.insert_erase hIF]
    · rintro ⟨ℓ, F'⟩ ht
      obtain ⟨hℓ, _, hF'le⟩ := hLmem ht
      have hnotMem : segAt ℓ hℓ ∉ F' := fun hmem ↦ by
        have := hF'le _ hmem; dsimp [segAt] at this; omega
      dsimp only
      rw [dite_eq_left hℓ, dite_eq_left hℓ]
      have hiff :
          (∀ v : Fin (N + 1), v.val < m + 1 - ℓ →
              v ∉ F'.biUnion ClusterSegment.sites → σ v = τ v) ↔
          (∀ v : Fin (N + 1), v.val < m + 1 →
              v ∉ (insert (segAt ℓ hℓ) F').biUnion ClusterSegment.sites → σ v = τ v) := by
        refine ⟨fun hcond v hv hnot ↦ hcond v ?_
          (fun hmem ↦ hnot (by rw [Finset.biUnion_insert]; exact Finset.mem_union_right _ hmem)),
          fun hcond v hv hnot ↦ hcond v (by omega) ?_⟩
        · by_contra hge; push Not at hge
          apply hnot
          rw [Finset.biUnion_insert]
          exact Finset.mem_union_left _ (ClusterSegment.mem_sites.mpr (by dsimp [segAt]; omega))
        · rw [Finset.biUnion_insert, Finset.mem_union]
          rintro (hvI | hvF')
          · have := (ClusterSegment.mem_sites.mp hvI).1; dsimp [segAt] at this; omega
          · exact hnot hvF'
      dsimp only [term]
      rw [Finset.prod_insert hnotMem]
      by_cases hcond : ∀ v : Fin (N + 1), v.val < m + 1 - ℓ →
          v ∉ F'.biUnion ClusterSegment.sites → σ v = τ v
      · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond), mul_comm]
      · rw [ite_eq_right hcond, ite_eq_right (mt hiff.mpr hcond), zero_mul]

theorem clusterPrefixSegmentSum_eq_truncatedExp_apply {N q r : ℕ}
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) :
    clusterPrefixSegmentSum (r := r) h hs β σ τ (N + 1) =
      truncatedExp (pathGraph N) (fun C ↦ r ≤ C.card) h β σ τ := by
  classical
  rw [truncatedExp_nearestNeighbor_eq_sum_noncommProd_segments h hs β, Matrix.sum_apply]
  let g : Finset (ClusterSegment N r) → ℂ := fun F ↦
    if ∀ v : Fin (N + 1), v ∉ F.biUnion ClusterSegment.sites → σ v = τ v then
      ∏ I ∈ F, clusterSegmentReducedOp h hs I β (σ ∘ I.window) (τ ∘ I.window)
    else 0
  have hrhs : (∑ F : { F : Finset (ClusterSegment N r) // IsDisjointSegmentFamily F },
      (F.val.noncommProd (fun I ↦ clusterSegmentOp h I β)
        (pairwise_commute_clusterSegmentOp h hs F.property β)) σ τ) =
      ∑ F : { F : Finset (ClusterSegment N r) // IsDisjointSegmentFamily F }, g F.val :=
    Finset.sum_congr rfl fun F _ ↦ noncommProd_clusterSegmentOp_apply h hs F.val F.property β σ τ
  rw [hrhs, ← Finset.sum_subtype (Finset.univ.filter IsDisjointSegmentFamily)
    (fun _ ↦ by simp) g]
  unfold clusterPrefixSegmentSum
  have hfilt : (Finset.univ : Finset (Finset (ClusterSegment N r))).filter
      (fun F ↦ IsDisjointSegmentFamily F ∧ ∀ I ∈ F, I.start + I.width ≤ N + 1) =
      Finset.univ.filter IsDisjointSegmentFamily := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    exact fun _ I _ ↦ I.end_le
  rw [hfilt]
  refine Finset.sum_congr rfl fun F _ ↦
    if_congr ⟨fun h v hv ↦ h v v.isLt hv, fun h v _ hv ↦ h v hv⟩ rfl rfl

end Segments

/-! ## Local open-boundary MPO for each segment `ρ_I` -/

section LocalSegmentMPO

/-- Every operator on `s ≤ r` sites of local dimension `q ≥ 1` has operator Schmidt rank at most
`q ^ r` across every chain cut. Supporting ALVV, arXiv:1602.08828v2, proof of `thm:cluster`,
lines 2028–2034. -/
theorem operatorSchmidtRank_cutOperator_le_pow_of_le {s q r : ℕ} (hq : 1 ≤ q) (hs : s ≤ r)
    (K : Matrix (Fin s → Fin q) (Fin s → Fin q) ℂ) (k : ℕ) :
    operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval s 0 k) K) ≤ q ^ r := by
  have hsum : (interval s 0 k).card + (interval s 0 k)ᶜ.card = s := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  rw [Matrix.operatorSchmidtRank_eq_rank_realignment]
  by_cases hle : (interval s 0 k).card ≤ (interval s 0 k)ᶜ.card
  · refine (Matrix.rank_le_card_height _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Fintype.card_fin,
      Finset.card_univ, Fintype.card_coe, ← pow_add]
    exact Nat.pow_le_pow_right hq (by omega)
  · refine (Matrix.rank_le_card_width _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Fintype.card_fin,
      Finset.card_univ]
    have hcard : Fintype.card { x : Fin s // x ∉ interval s 0 k } = (interval s 0 k)ᶜ.card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [hcard, ← pow_add]
    exact Nat.pow_le_pow_right hq (by omega)

/-- Every operator on `1 ≤ s ≤ r` sites of local dimension `q ≥ 1` admits a site-dependent MPO
tensor family of virtual dimension `q ^ r` satisfying ALVV's open-boundary vanishing conventions:
at the leftmost site (`p = 0`) only left virtual index `0` is nonzero, at the rightmost site
(`p = s - 1`) only right virtual index `0` is nonzero, and the `(0, 0)` entry of the product
reproduces the operator. ALVV, arXiv:1602.08828v2, proof of `thm:cluster`, lines 2068–2074. -/
theorem exists_segmentMPOTensor {s q r : ℕ} (hq : 1 ≤ q) (hs1 : 1 ≤ s) (hsr : s ≤ r)
    (K : Matrix (Fin s → Fin q) (Fin s → Fin q) ℂ) :
    ∃ T : Fin s → MPOTensor q (q ^ r),
      (∀ i j α₁ α₂, α₁.val ≠ 0 → T ⟨0, by omega⟩ (i, j) α₁ α₂ = 0) ∧
      (∀ i j α₁ α₂, α₂.val ≠ 0 → T ⟨s - 1, by omega⟩ (i, j) α₁ α₂ = 0) ∧
      ∀ σ τ : Fin s → Fin q,
        (List.ofFn (fun p : Fin s ↦ T p (σ p, τ p))).prod
          ⟨0, pow_pos hq r⟩ ⟨0, pow_pos hq r⟩ = K σ τ := by
  classical
  have hD : 1 ≤ q ^ r := one_le_pow₀ hq
  let ψ : EuclideanSpace ℂ (Fin s → Fin (q * q)) := WithLp.toLp 2
    (fun z ↦ K ((MPOTensor.pairCfgEquiv q s).symm z).1 ((MPOTensor.pairCfgEquiv q s).symm z).2)
  have hmps := isOpenMPS_of_cutMatrix_rank_le ψ (fun k ↦
    (MPOTensor.rank_pairedOperator_cutMatrix_eq K k).trans_le
      (operatorSchmidtRank_cutOperator_le_pow_of_le hq hsr K k))
  unfold IsOpenMPS at hmps
  rw [max_eq_right hD] at hmps
  obtain ⟨B, c, _, hψ⟩ := hmps
  let B' : OBCChainTensor (q * q) (q ^ r) s := B.smulSite ⟨0, by omega⟩ c
  let T : Fin s → MPOTensor q (q ^ r) := fun p (i, j) ↦ B'.zeroPad p (finProdFinEquiv (i, j))
  have hleft : ∀ i j α₁ α₂, α₁.val ≠ 0 → T ⟨0, by omega⟩ (i, j) α₁ α₂ = 0 := fun i j α₁ α₂ hα ↦ by
    change Matrix.zeroPad (q ^ r) (B'.tensor ⟨0, by omega⟩ (finProdFinEquiv (i, j))) α₁ α₂ = 0
    refine Matrix.zeroPad_apply_eq_zero _ fun hlt ↦ hα ?_
    have h0 : B'.bondDim (⟨0, by omega⟩ : Fin s).castSucc = 1 := B'.left_dim
    omega
  have hright : ∀ i j α₁ α₂, α₂.val ≠ 0 → T ⟨s - 1, by omega⟩ (i, j) α₁ α₂ = 0 :=
      fun i j α₁ α₂ hα ↦ by
    change Matrix.zeroPad (q ^ r) (B'.tensor ⟨s - 1, by omega⟩ (finProdFinEquiv (i, j))) α₁ α₂ = 0
    refine Matrix.zeroPad_apply_eq_zero _ fun hlt ↦ hα ?_
    have hlast : (⟨s - 1, by omega⟩ : Fin s).succ = Fin.last s := Fin.ext (by simp; omega)
    have h1 : B'.bondDim (⟨s - 1, by omega⟩ : Fin s).succ = 1 := hlast ▸ B'.right_dim
    omega
  refine ⟨T, hleft, hright, fun σ τ ↦ ?_⟩
  let : NeZero s := ⟨by omega⟩
  let P : Matrix (Fin (q ^ r)) (Fin (q ^ r)) ℂ :=
    (List.ofFn (fun p : Fin s ↦ T p (σ p, τ p))).prod
  have hPleft : ∀ α₁ α₂, α₁.val ≠ 0 → P α₁ α₂ = 0 := fun α₁ α₂ hα ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    dsimp only [P]
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    have h0eq : T 0 (σ 0, τ 0) α₁ γ = 0 := hleft (σ 0) (τ 0) α₁ γ hα
    rw [h0eq, zero_mul]
  have htr : Matrix.trace P = P ⟨0, pow_pos hq r⟩ ⟨0, pow_pos hq r⟩ := by
    rw [Matrix.trace, Finset.sum_eq_single ⟨0, pow_pos hq r⟩]
    · rfl
    · exact fun α _ hne ↦ hPleft α α (fun h0 ↦ hne (Fin.ext h0))
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  change P ⟨0, pow_pos hq r⟩ ⟨0, pow_pos hq r⟩ = K σ τ
  rw [← htr]
  have hB' : B'.coeff (MPOTensor.pairCfgEquiv q s (σ, τ)) = K σ τ := by
    have he := hψ (MPOTensor.pairCfgEquiv q s (σ, τ))
    simp only [ψ, Equiv.symm_apply_apply] at he
    rw [OBCChainTensor.coeff_smulSite]
    simpa only [Pi.smul_apply, smul_eq_mul] using he.symm
  rw [← hB', ← B'.coeff_zeroPad (MPOTensor.pairCfgEquiv q s (σ, τ)),
    MPSChainTensor.coeff, MPSChainTensor.eval_eq_prod_ofFn]
  rfl

/-- Chosen local open-boundary MPO tensor of virtual dimension `q ^ r` for the connected-component
operator `ρ_I` on segment `I`. ALVV, arXiv:1602.08828v2, proof of `thm:cluster`, lines
2068–2074. -/
noncomputable def clusterSegmentMPOTensor {N q r : ℕ} (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (I : ClusterSegment N r) (β : ℝ) : Fin I.width → MPOTensor q (q ^ r) :=
  (exists_segmentMPOTensor hq (by have := I.two_le_width; omega) I.width_le
    (clusterSegmentReducedOp h hs I β)).choose

theorem clusterSegmentMPOTensor_first_eq_zero {N q r : ℕ} (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (I : ClusterSegment N r) (β : ℝ) (i j : Fin q) (α₁ α₂ : Fin (q ^ r)) (hα : α₁.val ≠ 0) :
    clusterSegmentMPOTensor hq h hs I β ⟨0, by have := I.two_le_width; omega⟩ (i, j) α₁ α₂ = 0 :=
  (exists_segmentMPOTensor hq (by have := I.two_le_width; omega) I.width_le
    (clusterSegmentReducedOp h hs I β)).choose_spec.1 i j α₁ α₂ hα

theorem clusterSegmentMPOTensor_last_eq_zero {N q r : ℕ} (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (I : ClusterSegment N r) (β : ℝ) (i j : Fin q) (α₁ α₂ : Fin (q ^ r)) (hα : α₂.val ≠ 0) :
    clusterSegmentMPOTensor hq h hs I β ⟨I.width - 1, by have := I.two_le_width; omega⟩
      (i, j) α₁ α₂ = 0 :=
  (exists_segmentMPOTensor hq (by have := I.two_le_width; omega) I.width_le
    (clusterSegmentReducedOp h hs I β)).choose_spec.2.1 i j α₁ α₂ hα

theorem clusterSegmentMPOTensor_prod_apply_zero_zero {N q r : ℕ} (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (I : ClusterSegment N r) (β : ℝ) (σ τ : Fin I.width → Fin q) :
    (List.ofFn (fun p : Fin I.width ↦ clusterSegmentMPOTensor hq h hs I β p (σ p, τ p))).prod
        ⟨0, pow_pos hq r⟩ ⟨0, pow_pos hq r⟩ =
      clusterSegmentReducedOp h hs I β σ τ :=
  (exists_segmentMPOTensor hq (by have := I.two_le_width; omega) I.width_le
    (clusterSegmentReducedOp h hs I β)).choose_spec.2.2 σ τ

end LocalSegmentMPO

end TNLean.MPS.AreaLaw
