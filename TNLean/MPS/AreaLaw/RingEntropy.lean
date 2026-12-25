/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.ManyBody.Sites.RegionState
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.ManyBody.Entropy.RegionEntropyInequalities
import QICLean.ManyBody.Sites.BlockState
import QICLean.ManyBody.Sites.Relabel
import TNLean.MPS.AreaLaw.ProjectorFactorization.AreaLaw
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.RingRegions

/-!
# The area law for arcs of a ring

Hastings' area law bounds the entropy of an initial segment of an open chain in the ground state of
a gapped Hamiltonian. An arc of a ring has two ends, and folding the ring reduces it to the open
chain: merge the sites of the ring in pairs that are reflections of one another in the middle of the
arc. The pairs form an open chain whose local dimension is the square of the original one, the
interaction still couples neighbouring sites only, and the arc is an initial segment.

## Main results

* `TNLean.MPS.AreaLaw.exists_regionEntropy_blockPreimage_le`: the area law for a system whose sites
  are merged into an open chain.
* `TNLean.MPS.AreaLaw.exists_regionEntropy_ring_le`: the entropy of an arc of a ring of even length
  is bounded by a constant that depends only on the local dimension, the interaction strength and
  the gap.

## References

* M. B. Hastings, *An area law for one-dimensional quantum systems*, arXiv:0705.2024.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix ManyBody

namespace TNLean.MPS.AreaLaw

/-- Coordinates of a system of local dimension `d` in which its blocks of `c` sites are the sites of
a chain of local dimension `d ^ c`. -/
private theorem exists_chain_coordinates {d c : ℕ} {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
    (f : V → Fin L) (hf : ∀ b, (blockPreimage f {b}).card = c) :
    ∃ e : (V → Fin d) ≃ (Fin L → Fin (d ^ c)),
      (∀ {T : Finset V} {A : Matrix (V → Fin d) (V → Fin d) ℂ},
        A ∈ supportedOperators (fun _ : V ↦ Fin d) T →
        reindex e e A ∈ supportedOperators (fun _ : Fin L ↦ Fin (d ^ c)) (T.image f)) ∧
      ∀ (Ω : EuclideanSpace ℂ (V → Fin d)) (D : Finset (Fin L)),
        regionEntropy (X := fun _ ↦ Fin (d ^ c)) (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e Ω) D =
          regionEntropy (X := fun _ ↦ Fin d) Ω (blockPreimage f D) := by
  let g (b : Fin L) : blockSystem f (fun _ : V ↦ Fin d) b ≃ Fin (d ^ c) :=
    Fintype.equivFinOfCardEq (by
      change Fintype.card ({v // v ∈ blockPreimage f {b}} → Fin d) = _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hf])
  clear_value g
  let e₁ := (blockConfigEquiv f fun _ : V ↦ Fin d).symm
  let e₂ := siteConfigurationEquiv (X' := fun _ : Fin L ↦ Fin (d ^ c)) (Equiv.refl _) g
  refine ⟨e₁.trans e₂, fun {T A} hA ↦ ?_, fun Ω D ↦ ?_⟩
  · have h1 : reindex e₁ e₁ A ∈ supportedOperators (blockSystem f fun _ : V ↦ Fin d) (T.image f) :=
      reindex_blockConfigEquiv_symm_mem_supportedOperators (X := fun _ : V ↦ Fin d) f hA
    have h2 : reindex (e₁.trans e₂) (e₁.trans e₂) A = reindex e₂ e₂ (reindex e₁ e₁ A) := rfl
    rw [h2]
    exact reindex_siteConfigurationEquiv_mem_supportedOperators
      (X := blockSystem f fun _ : V ↦ Fin d) (X' := fun _ : Fin L ↦ Fin (d ^ c)) (Equiv.refl _)
      g (fun _ ↦ Iff.rfl) h1
  · rw [← regionEntropy_blockVector (X := fun _ : V ↦ Fin d)]
    exact regionEntropy_relabel (X := blockSystem f fun _ : V ↦ Fin d)
      (X' := fun _ : Fin L ↦ Fin (d ^ c)) D D (Equiv.refl _)
      (fun _ ↦ Iff.rfl) g (blockVector (X := fun _ : V ↦ Fin d) f Ω)

/-- **The area law for a system merged into an open chain.** Let `f` merge the sites of a finite
system of local dimension `d` into the sites of an open chain, `c` sites to one, so that every term
of the interaction acts on at most two consecutive sites of the chain, and at most `M` terms act on
the same sites of the chain. The entropy of the union of the first `m` blocks in the ground state of
a gapped Hamiltonian is bounded by a constant that depends only on `d`, `c`, `M`, the norm of the
terms and the gap. -/
theorem exists_regionEntropy_blockPreimage_le (d c M : ℕ) [NeZero d] {J δ : ℝ} (hJ : 0 ≤ J)
    (hδ : 0 < δ) :
    ∃ S : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] {L : ℕ} (f : V → Fin L),
      (∀ b, (blockPreimage f {b}).card = c) →
      ∀ {ι : Type} [Fintype ι] {T : ι → Finset V} (Φ : Interaction (fun _ : V ↦ Fin d) T),
      (∀ i, IsChainSupport L 1 ((T i).image f)) →
      (∀ X : Finset (Fin L), (Finset.univ.filter fun i ↦ (T i).image f = X).card ≤ M) →
      (∀ i, (Φ.term i).IsHermitian) → (∀ i, ‖Φ.term i‖ ≤ J) →
      ∀ {E : ℝ} {Ω : EuclideanSpace ℂ (V → Fin d)}, ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∀ m : ℕ, regionEntropy (X := fun _ ↦ Fin d) Ω (blockPreimage f (interval L 0 m)) ≤ S := by
  classical
  obtain ⟨K, -, hK⟩ := Hastings.exists_regionEntropy_prefix_le 1
  have hMJ : 0 ≤ M * J := by positivity
  refine ⟨Hastings.areaLawBound (6 * lemmaOneEndpointLength 1 (M * J) δ)
    (max (K * lemmaOneEndpointLength 1 (M * J) δ ^ 3) 1) (d ^ c),
    fun {V _ _ L} f hf {ι _ T} Φ hT hM hherm hnorm {E Ω} hΩ hgap hline m ↦ ?_⟩
  have hq : NeZero (d ^ c) := ⟨pow_ne_zero _ (NeZero.ne d)⟩
  obtain ⟨e, hsupp', hent⟩ := exists_chain_coordinates (d := d) f hf
  have hsupp (i : ι) := hsupp' (Φ.mem i)
  -- the interaction of the chain
  let Ψ : ChainInteraction L (d ^ c) 1 :=
    { term := fun X ↦ ∑ i with (T i).image f = X.val, reindex e e (Φ.term i)
      mem := fun X ↦ sum_mem fun i hi ↦ (Finset.mem_filter.mp hi).2 ▸ hsupp i }
  have hΨ : Ψ.hamiltonian = reindex e e Φ.hamiltonian := by
    have h : ∀ i, (T i).image f ∈ Finset.univ.map (Function.Embedding.subtype _) := fun i ↦
      Finset.mem_map.mpr ⟨⟨_, hT i⟩, Finset.mem_univ _, rfl⟩
    calc _ = ∑ X ∈ Finset.univ.map (Function.Embedding.subtype (IsChainSupport L 1)),
          ∑ i with (T i).image f = X, reindex e e (Φ.term i) := (Finset.sum_map _ _ _).symm
      _ = ∑ i, reindex e e (Φ.term i) := Finset.sum_fiberwise_of_maps_to (fun i _ ↦ h i) _
      _ = _ := (map_sum (reindexLinearEquiv ℂ ℂ e e) _ _).symm
  have h1 := hK hMJ hδ Ψ (fun X ↦ isSelfAdjoint_sum _ fun i _ ↦ (hherm i).submatrix _)
    (fun X ↦ (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ J fun i _ ↦
      (norm_submatrix_equiv_le _ e.symm).trans (hnorm i)).trans (by
        rw [nsmul_eq_mul]; gcongr; exact hM _)))
    (E₀ := E) (Ω := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e Ω)
    ((LinearIsometryEquiv.norm_map _ _).trans hΩ)
    (by rw [hΨ]; exact (isGapped_reindex_iff e).mpr hgap)
    (by rw [hΨ]; exact groundSpace_reindex_eq_span e hline) m
  rwa [hent] at h1

/-! ### Folding the ring -/

section Fold

variable {N L p : ℕ}

/-- The number of steps from the site `p` to the site `j` of the ring of `N` sites, in the direction
of the ring. -/
private def steps (N p j : ℕ) : ℕ := if p ≤ j then j - p else j + N - p

/-- The folding of the ring of `2 L` sites into an open chain of `L` sites that identifies the
`k`-th site from `p` on with the `k`-th site before `p`. -/
private def fold (hN : N = 2 * L) (hp : p ≤ N) (j : Fin N) : Fin L :=
  ⟨min (steps N p j.val) (N - 1 - steps N p j.val), by
    have := j.isLt; unfold steps; split_ifs <;> omega⟩

private theorem val_fold (hN : N = 2 * L) (hp : p ≤ N) (j : Fin N) :
    (fold hN hp j).val = min (steps N p j.val) (N - 1 - steps N p j.val) :=
  rfl

private theorem card_blockPreimage_fold (hN : N = 2 * L) (hp : p ≤ N) (b : Fin L) :
    (blockPreimage (fold hN hp) {b}).card = 2 := by
  have hb := b.isLt
  let x : Fin N := ⟨if p + b.val < N then p + b.val else p + b.val - N, by split_ifs <;> omega⟩
  let y : Fin N := ⟨if b.val < p then p - 1 - b.val else p + N - 1 - b.val, by split_ifs <;> omega⟩
  refine Finset.card_eq_two.mpr ⟨x, y, fun h ↦ ?_, ?_⟩
  · have h1 := congrArg Fin.val h
    simp only [x, y] at h1
    split_ifs at h1 <;> omega
  · ext j
    have hj := j.isLt
    rw [mem_blockPreimage_singleton, Fin.ext_iff, val_fold, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.ext_iff]
    simp only [x, y, steps]
    split_ifs <;> omega

private theorem blockPreimage_fold_interval (hN : N = 2 * L) {s m : ℕ} (hp : s + m ≤ N)
    (hm : s + 2 * m ≤ N) :
    blockPreimage (fold hN hp) (interval L 0 m) = interval N s (s + 2 * m) := by
  ext j
  have hj := j.isLt
  rw [Finset.mem_filter, mem_interval, mem_interval, val_fold]
  simp only [Finset.mem_univ, true_and, steps]
  split_ifs <;> omega

private theorem isChainSupport_image_fold [NeZero N] (hN : N = 2 * L) (hp : p ≤ N) (i : Fin N) :
    IsChainSupport L 1 (((Finset.range 2).image fun k : ℕ ↦ i + Fin.ofNat N k).image
      (fold hN hp)) := by
  have hi := i.isLt
  have h0 : ((i + Fin.ofNat N 0 : Fin N)).val = i.val := by
    simp
  have h1 : ((i + Fin.ofNat N 1 : Fin N)).val = if i.val + 1 < N then i.val + 1 else 0 := by
    rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show i.val + 1 = N by omega, Nat.mod_self]
  refine ⟨by simp, fun x hx y hy ↦ ?_⟩
  rw [Finset.image_image, Finset.mem_image] at hx hy
  obtain ⟨k, hk, rfl⟩ := hx
  obtain ⟨k', hk', rfl⟩ := hy
  rw [Finset.mem_range] at hk hk'
  simp only [Function.comp_apply, val_fold]
  interval_cases k <;> interval_cases k' <;> simp only [h0, h1, steps] <;> split_ifs <;> omega

/-- At most four bonds of the ring are folded onto the same sites. -/
private theorem card_bonds_fold_le [NeZero N] (hN : N = 2 * L) (hp : p ≤ N) (X : Finset (Fin L)) :
    (Finset.univ.filter fun i : Fin N ↦ ((Finset.range 2).image fun k : ℕ ↦ i + Fin.ofNat N k).image
      (fold hN hp) = X).card ≤ 4 := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · rw [Finset.card_eq_zero.mpr]
    · omega
    · refine Finset.filter_eq_empty_iff.mpr fun i _ h ↦ ?_
      exact (isChainSupport_image_fold hN hp i).1.ne_empty h
  · calc _ ≤ ((blockPreimage (fold hN hp) {b}).biUnion fun x ↦ Finset.univ.filter fun i : Fin N ↦
          x ∈ (Finset.range 2).image fun k : ℕ ↦ i + Fin.ofNat N k).card := by
          refine Finset.card_le_card fun i hi ↦ ?_
          obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp ((Finset.mem_filter.mp hi).2.symm ▸ hb)
          exact Finset.mem_biUnion.mpr ⟨x, (mem_blockPreimage_singleton _).mpr hxb,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      _ ≤ (blockPreimage (fold hN hp) {b}).card * 2 :=
          Finset.card_biUnion_le_card_mul _ _ _ fun x _ ↦ card_filter_mem_image_range_le 2 x
      _ = 4 := by rw [card_blockPreimage_fold]

end Fold

/-- **The area law for arcs of a ring.** On every ring of even length, the entropy of an arc in the
unique ground state of a nearest-neighbour translation-invariant Hamiltonian with a gap at least `δ`
is bounded by a constant that depends only on the local dimension, on a bound `J` for the norm of
the two-site term and on `δ`. -/
theorem exists_regionEntropy_ring_le (d : ℕ) [NeZero d] {J δ : ℝ} (hJ : 0 ≤ J) (hδ : 0 < δ) :
    ∃ S : ℝ, ∀ {N : ℕ} [NeZero N], Even N → ∀ {h : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ},
      h.IsHermitian → ‖h‖ ≤ J → ∀ {E : ℝ} {Ω : EuclideanSpace ℂ (Fin N → Fin d)}, ‖Ω‖ = 1 →
      IsGapped (Interaction.translationInvariant N h).hamiltonian E δ →
      groundSpace (Interaction.translationInvariant N h).hamiltonian E = Submodule.span ℂ {Ω} →
      ∀ s t : ℕ, regionEntropy (X := fun _ ↦ Fin d) Ω (interval N s t) ≤ S := by
  obtain ⟨S, hS⟩ := exists_regionEntropy_blockPreimage_le d 2 4 hJ hδ
  refine ⟨S + Real.log d, fun {N _} hN {h} hh hhJ {E Ω} hΩ hgap hline s t ↦ ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, N = 2 * L := hN.two_dvd
  have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have heven (s m : ℕ) (hm : s + 2 * m ≤ N) :
      regionEntropy (X := fun _ ↦ Fin d) Ω (interval N s (s + 2 * m)) ≤ S := by
    have hp : s + m ≤ N := by omega
    rw [← blockPreimage_fold_interval hL hp hm]
    exact hS (fold hL hp) (card_blockPreimage_fold hL hp) _ (isChainSupport_image_fold hL hp)
      (card_bonds_fold_le hL hp) (Interaction.isHermitian_translationInvariant_term hh)
      (fun i ↦ (Interaction.norm_translationInvariant_term_le h i).trans hhJ) hΩ hgap hline m
  -- an arc of odd length is an arc of even length without one site
  have hodd (x : Fin N) {R : Finset (Fin N)} (hx : Disjoint R {x})
      (hR : regionEntropy (X := fun _ ↦ Fin d) Ω (R ∪ {x}) ≤ S) :
      regionEntropy (X := fun _ ↦ Fin d) Ω R ≤ S + Real.log d := by
    have h1 := regionEntropy_le_union_add (fun _ : Fin N ↦ Fin d) hΩ hx
    have h2 := regionEntropy_le_card_mul_log hΩ {x}
    rw [Finset.card_singleton, Nat.cast_one, one_mul] at h2
    linarith
  wlog ht : t ≤ N generalizing t with H
  · rw [show interval N s t = interval N s N by
      ext i; have := i.isLt; simp only [mem_interval]; omega]
    exact H N le_rfl
  rcases Nat.lt_or_ge t s with hst | hst
  · rw [show interval N s t = interval N 0 (0 + 2 * 0) by
      ext i; simp only [mem_interval]; omega]
    linarith [heven 0 0 (by omega)]
  rcases Nat.even_or_odd' (t - s) with ⟨m, hm | hm⟩
  · rw [show t = s + 2 * m by omega]
    linarith [heven s m (by omega)]
  · rcases Nat.lt_or_ge t N with htN | htN
    · refine hodd ⟨t, htN⟩ (by simp) ?_
      rw [show interval N s t ∪ {⟨t, htN⟩} = interval N s (s + 2 * (m + 1)) by
        ext i; simp only [Finset.mem_union, mem_interval, Finset.mem_singleton, Fin.ext_iff]; omega]
      exact heven s (m + 1) (by omega)
    · refine hodd ⟨s - 1, by omega⟩ (by simp; omega) ?_
      rw [show interval N s t ∪ {⟨s - 1, by omega⟩} = interval N (s - 1) (s - 1 + 2 * (m + 1)) by
        ext i; simp only [Finset.mem_union, mem_interval, Finset.mem_singleton, Fin.ext_iff]; omega]
      exact heven (s - 1) (m + 1) (by omega)

end TNLean.MPS.AreaLaw
