/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.StripGap
public import TNLean.PEPS.ParentHamiltonian.Gap.Plaquette
import TNLean.PEPS.ParentHamiltonian.Gap.PlaquetteOptimal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import QICLean.Spectral.Gap.WeightedPositiveKernel
import TNLean.PEPS.ParentHamiltonian.Region.RegionFullGroundSpace
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Spectral.Gap.EigenvalueGap
import TNLean.PEPS.Injectivity.Normal.NormalSquareInjectivity
import TNLean.PEPS.ParentHamiltonian.Injective.InjectiveRegionSupport
import TNLean.PEPS.ParentHamiltonian.Regular.RegionEntanglementBound

/-!
# A finite boundary test for the two-dimensional patch parent

Use two independent coordinates which vary by at most one on the edges.
There is a canonical parent penalty on each two-by-two array of cells.
Within a translated window, the strip theorem gives a gap by testing only
rectangles of width three and bounded height, and rectangles of size two
by three. The plaquette theorem turns these local bounds into a gap above
the global kernel. The argument includes windows clipped at a physical edge.

For singular tensors the kernel need not be the open space of the union.
-/

@[expose] public section

open Matrix ManyBody Finset
open scoped ComplexOrder

namespace TNLean.PEPS.Overlap.StripCover

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {d : ℕ} (A : Tensor Γ d) {D : Finset V} {n r m : ℕ}
    (a : StripCover Γ D n) (b : StripCover Γ D r)

/-- The cells from `(x,y)` to `(x+s+1,y+t+1)`, both included. -/
def rect (x y s t : ℕ) : Finset V :=
  D.filter fun v ↦ (x ≤ a.index v ∧ a.index v ≤ x + s + 1) ∧
    y ≤ b.index v ∧ b.index v ≤ y + t + 1

/-- One term of the patch parent has this support. -/
def tile (x y : ℕ) := a.rect b x y 0 0

/-- Every pair of consecutive layers in each of the two coordinates. -/
def grid (i : Fin (n + 1) × Fin (r + 1)) := a.tile b i.1 i.2

/-- The first set of boundary tests involves at most `m+1` rows.
The second involves only two columns and three rows. -/
def HasBoxes (m : ℕ) (ε η : ℝ) : Prop :=
  (∀ x y t, x < n → y + t ≤ r → t < m →
    PairBound A (a.rect b x y 0 t) (a.rect b (x + 1) y 0 t) ε) ∧
  (∀ x y, x ≤ n → y < r →
    PairBound A (a.tile b x y) (a.tile b x (y + 1)) η)

/-- All bounded-window hypotheses from tests on the middle and right tensors. -/
theorem HasBoxes.of_corrections {m : ℕ} {ε η : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε < 1) (hη : 0 ≤ η) (hη1 : η < 1)
    (hc : ∀ x y t, x < n → y + t ≤ r → t < m →
      (Triplet.ofPair (a.rect b x y 0 t) (a.rect b (x + 1) y 0 t)).HasCorrection A ε)
    (hr : ∀ x y, x ≤ n → y < r →
      (Triplet.ofPair (a.tile b x y) (a.tile b x (y + 1))).HasCorrection A η) :
    a.HasBoxes A b m ε η :=
  ⟨fun x y t hi hj ht ↦ PairBound.of_correction A _ _ hε hε1 (hc x y t hi hj ht),
    fun x y hi hj ↦ PairBound.of_correction A _ _ hη hη1 (hr x y hi hj)⟩

/-- All bounded-window hypotheses from tests of the middle tensors alone. -/
theorem HasBoxes.of_factorizations {m : ℕ} {ε η : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε < 1) (hη : 0 ≤ η) (hη1 : η < 1)
    (hc : ∀ x y t, x < n → y + t ≤ r → t < m →
      (Triplet.ofPair (a.rect b x y 0 t) (a.rect b (x + 1) y 0 t)).HasFactorization A ε)
    (hr : ∀ x y, x ≤ n → y < r →
      (Triplet.ofPair (a.tile b x y) (a.tile b x (y + 1))).HasFactorization A η) :
    a.HasBoxes A b m ε η :=
  ⟨fun x y t hi hj ht ↦ PairBound.of_factorization A _ _ hε hε1 (hc x y t hi hj ht),
    fun x y hi hj ↦ PairBound.of_factorization A _ _ hη hη1 (hr x y hi hj)⟩

private def columns (x y s t : ℕ) : StripCover Γ (a.rect b x y s t) s where
  index v := a.index v - x
  bounded v hv := by
    simp only [rect, mem_filter] at hv
    omega
  step v hv u hu h := by
    have := a.step v (mem_filter.mp hv).1 u (mem_filter.mp hu).1 h
    omega

private def rows (x y s t : ℕ) (i : Fin (s + 1)) :
    StripCover Γ ((a.columns b x y s t).strip i) t where
  index v := b.index v - y
  bounded v hv := by
    simp only [strip, rect, mem_filter] at hv
    omega
  step v hv u hu h := by
    have := b.step v (mem_filter.mp (mem_filter.mp hv).1).1
      u (mem_filter.mp (mem_filter.mp hu).1).1 h
    omega

variable {x y s t : ℕ}

omit [Fintype V] [DecidableRel Γ.Adj] [LinearOrder V] in
private lemma columns_strip (i : ℕ) (hi : i ≤ s) :
    (a.columns b x y s t).strip i = a.rect b (x + i) y 0 t := by
  ext v
  simp only [strip, columns, rect, mem_filter]
  grind

omit [Fintype V] [DecidableRel Γ.Adj] [LinearOrder V] in
private lemma rows_strip (i : Fin (s + 1)) (j : ℕ) (hj : j ≤ t) :
    (a.rows b x y s t i).strip j = a.tile b (x + i) (y + j) := by
  ext v
  have := i.isLt
  simp only [strip, rows, columns, tile, rect, mem_filter]
  grind

/-- Spectral test within any rectangle with at most `m+1` rows. Its
width can be arbitrary. Even a zero PEPS is allowed in this estimate. -/
theorem rect_gap {ε η : ℝ}
    (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hη : 0 ≤ η) (hη2 : 2 * η < 1)
    (hf : a.HasBoxes A b m ε η) (hx : x + s ≤ n) (hy : y + t ≤ r) (ht : t < m) :
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (∑ i : Fin (s + 1) × Fin (t + 1), penalty A (a.tile b (x + i.1) (y + i.2))) μ →
        μ = 0 ∨ (((1 - 2 * η) * (1 - 2 * ε) : ℝ) : ℂ) ≤ μ := by
  let c := a.columns b x y s t
  let f := a.rows b x y s t
  have hc : c.HasBounds A ε := by
    intro i hi
    dsimp [c]
    rw [columns_strip _ _ _ hi.le, columns_strip _ _ _ hi]
    exact hf.1 _ _ _ (by omega) hy ht
  have hr (i) : (f i).HasBounds A η := by
    intro j hj
    dsimp [f]
    rw [rows_strip _ _ _ _ hj.le, rows_strip _ _ _ _ hj]
    exact hf.2 _ _ (by omega) (by omega)
  have he (i : Fin (s + 1) × Fin (t + 1)) :
      a.tile b (x + i.1) (y + i.2) = c.patch f i :=
    (a.rows_strip b i.1 i.2 (Nat.le_of_lt_succ i.2.isLt)).symm
  simp_rw [he]
  have hp := LinearMap.isPositive_sum univ
    (fun i _ ↦ penalty_positive A (c.patch f i))
  have hk : ground A (a.rect b x y s t) ≤ (∑ i, penalty A (c.patch f i)).ker := by
    rw [WeightedPositiveKernel.ker_sum_eq_iInf (fun i ↦ penalty_positive A (c.patch f i))]
    exact le_iInf fun i ↦ ground_antitone A
      (fun _ h ↦ (mem_filter.mp (mem_filter.mp h).1).1)
  have hl := c.patch_comparison A f hε hε2 hc hη hη2 hr
  have hq : (ground A (a.rect b x y s t))ᗮ.starProjection.toLinearMap =
      penalty A (a.rect b x y s t) := LinearMap.ext (ground_orthogonal_projection A _)
  rw [← hq] at hl
  refine hp.forall_hasEigenvalue_iff_re_inner.mpr fun v hv ↦ ?_
  exact ((hp.smul_starProjection_orthogonal_le_iff hk).mp hl v
    (Submodule.orthogonal_le hk hv)).trans_eq (inner_re_symm (𝕜 := ℂ) _ _)

private def pos (i : Fin (n + 1) × Fin (r + 1)) : Plaquette.Plane :=
  ![i.1.val, i.2.val]

private lemma pos_injective : Function.Injective (pos (n := n) (r := r)) := by
  intro i j h
  have hx : (i.1.val : ℤ) = j.1.val := congrFun h 0
  have hy : (i.2.val : ℤ) = j.2.val := congrFun h 1
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

omit [Fintype V] [DecidableRel Γ.Adj] [LinearOrder V] in
private lemma disjoint_grid (i j : Fin (n + 1) × Fin (r + 1))
    (h : Plaquette.Far (pos j - pos i)) : Disjoint (a.grid b i) (a.grid b j) := by
  rw [disjoint_left]
  intro v hv hv'
  simp only [grid, tile, rect, mem_filter] at hv hv'
  obtain ⟨k, hk⟩ := h
  apply (not_lt.mpr hk)
  rw [abs_lt]
  fin_cases k <;> simp [pos] <;> omega

private lemma commute_grid (i j : Fin (n + 1) × Fin (r + 1))
    (h : Plaquette.Far (pos j - pos i)) :
    Commute (penalty A (a.grid b i)) (penalty A (a.grid b j)) := by
  have hc := commute_of_mem_supportedOperators_of_disjoint
    (place_mem_supportedOperators (X := fun _ ↦ Fin d)
      (canonicalRegionParentInteraction A (a.grid b i)))
    (place_mem_supportedOperators (canonicalRegionParentInteraction A (a.grid b j)))
    (a.disjoint_grid b i j h)
  apply LinearMap.ext
  intro v
  simpa only [penalty, mul_apply_eq_comp, toEuclideanLin_mul_apply] using!
    congrArg (fun M ↦ toEuclideanLin M v) hc.eq

private lemma clipped {z : ℤ} {i : Fin (n + 1)} (hi : z ≤ (i.val : ℤ) ∧ i.val < z + m) :
    ∃ x s, x + s ≤ n ∧ s < m ∧ ∀ j : Fin (n + 1),
      (z ≤ (j.val : ℤ) ∧ j.val < z + m) ↔ x ≤ j.val ∧ j.val ≤ x + s := by
  refine ⟨z.toNat, min n (z + m - 1).toNat - z.toNat, by omega, by omega, fun j ↦ ?_⟩
  omega

private lemma window_eq (z : Plaquette.Plane) (hx : x + s ≤ n) (hy : y + t ≤ r)
    (h₁ : ∀ i : Fin (n + 1), (z 0 ≤ i.val ∧ (i.val : ℤ) < z 0 + m) ↔
      x ≤ i.val ∧ i.val ≤ x + s)
    (h₂ : ∀ j : Fin (r + 1), (z 1 ≤ j.val ∧ (j.val : ℤ) < z 1 + m) ↔
      y ≤ j.val ∧ j.val ≤ y + t) :
    ∑ i : Fin (s + 1) × Fin (t + 1), penalty A (a.tile b (x + i.1) (y + i.2)) =
      ∑ i ∈ Plaquette.window pos m z, penalty A (a.grid b i) := by
  have he (i : Fin (n + 1) × Fin (r + 1)) : i ∈ Plaquette.window pos m z ↔
      (x ≤ i.1.val ∧ i.1.val ≤ x + s) ∧ (y ≤ i.2.val ∧ i.2.val ≤ y + t) := by
    rw [Plaquette.mem_window, ← h₁, ← h₂]
    exact ⟨fun h ↦ ⟨h 0, h 1⟩,
      fun h k ↦ by fin_cases k <;> first | exact h.1 | exact h.2⟩
  let shift (i : Fin (s + 1) × Fin (t + 1)) : Fin (n + 1) × Fin (r + 1) :=
    (⟨x + i.1.val, by omega⟩, ⟨y + i.2.val, by omega⟩)
  refine sum_bij (fun i _ ↦ shift i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _
    rw [he]
    dsimp [shift]
    omega
  · intro i _ j _ hij
    simp only [shift, Prod.mk.injEq, Fin.mk.injEq, add_right_inj] at hij
    exact Prod.ext (Fin.ext hij.1) (Fin.ext hij.2)
  · intro i hi
    rw [he] at hi
    refine ⟨(⟨i.1.val - x, by omega⟩, ⟨i.2.val - y, by omega⟩), mem_univ _, ?_⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp [shift] <;> omega

/-- The lower bound obtained by using squares of `m` by `m` plaquettes. -/
noncomputable def finiteBound (m : ℕ) [NeZero m] (ε η : ℝ) :=
  Plaquette.mean m / Plaquette.shared m *
    ((1 - 2 * η) * (1 - 2 * ε) - Plaquette.threshold m)

variable [NeZero m] {ε η : ℝ}

theorem finiteBound_pos (hm : 2 ≤ m) (h : Plaquette.threshold m < (1 - 2 * η) * (1 - 2 * ε)) :
    0 < finiteBound m ε η :=
  mul_pos (div_pos Plaquette.mean_pos (Plaquette.shared_pos hm)) (sub_pos.mpr h)

/-- **Finite tests on the boundary maps imply a bulk gap above the kernel.**
Only the `HasBoxes` tests on arrays with at most `m+1` rows are required.
No global intersection property or translation invariance is assumed. -/
theorem finite_spectrum (hm : 2 ≤ m)
    (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hη : 0 ≤ η) (hη2 : 2 * η < 1)
    (hf : a.HasBoxes A b m ε η) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, penalty A (a.grid b i)) μ →
      μ = 0 ∨ (finiteBound m ε η : ℂ) ≤ μ := by
  refine Plaquette.gap hm pos_injective (fun i ↦ penalty A (a.grid b i))
    (fun _ ↦ place_canonical_isSymmetricProjection A _) (a.commute_grid A b)
    (mul_pos (sub_pos.mpr hη2) (sub_pos.mpr hε2)).le ?_
  intro z
  rcases (Plaquette.window (pos (n := n) (r := r)) m z).eq_empty_or_nonempty with he | ⟨i, hi⟩
  · rw [he, sum_empty]
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    exact Or.inl ((smul_eq_zero.mp hv.apply_eq_smul.symm).resolve_right hv.2)
  · rw [Plaquette.mem_window] at hi
    obtain ⟨x, s, hx, _, h₁⟩ := clipped (i := i.1) (z := z 0) (m := m) (hi 0)
    obtain ⟨y, t, hy, ht, h₂⟩ := clipped (i := i.2) (z := z 1) (m := m) (hi 1)
    rw [← a.window_eq A b z hx hy h₁ h₂]
    exact a.rect_gap A b hε hε2 hη hη2 hf hx hy ht

/-- The intersection of all patch spaces, possibly strictly larger than
the open space of the union for singular tensors. -/
noncomputable def gridGround : Submodule ℂ (EuclideanSpace ℂ (V → Fin d)) :=
  ⨅ i, ground A (a.grid b i)

theorem ground_le_gridGround : ground A D ≤ a.gridGround A b :=
  le_iInf fun _ ↦ ground_antitone A (filter_subset _ _)

theorem grid_ker : (∑ i, penalty A (a.grid b i)).ker = a.gridGround A b :=
  WeightedPositiveKernel.ker_sum_eq_iInf (fun i ↦ penalty_positive A (a.grid b i))

/-- The finite test in operator form, for use with general local parents. -/
theorem finite_comparison (hm : 2 ≤ m)
    (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hη : 0 ≤ η) (hη2 : 2 * η < 1)
    (hf : a.HasBoxes A b m ε η) :
    (finiteBound m ε η : ℂ) • (a.gridGround A b)ᗮ.starProjection.toLinearMap ≤
      ∑ i, penalty A (a.grid b i) := by
  rw [← a.grid_ker A b]
  have hp := LinearMap.isPositive_sum univ (fun i _ ↦ penalty_positive A (a.grid b i))
  exact hp.smul_orthogonal_ker_projection_le_of_forall_hasEigenvalue
    (a.finite_spectrum A b hm hε hε2 hη hη2 hf)

/-- **The patch parent has a gap above its full ground space**, which
can be degenerate. A nonzero open state suffices to ensure nonemptiness. -/
theorem finite_gap (hne : a.gridGround A b ≠ ⊥) (hm : 2 ≤ m)
    (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hη : 0 ≤ η) (hη2 : 2 * η < 1)
    (hf : a.HasBoxes A b m ε η) :
    let R := a.grid b
    let H := (Interaction.ofPlace (X := fun _ ↦ Fin d) R
      (fun i ↦ canonicalRegionParentInteraction A (R i))).hamiltonian
    groundSpace H 0 = a.gridGround A b ∧ IsGapped H 0 (finiteBound m ε η) := by
  dsimp only
  rw [isGapped_zero_iff, groundSpace_zero, Interaction.hamiltonian_ofPlace, map_sum]
  exact ⟨a.grid_ker A b, (a.grid_ker A b).symm ▸ hne,
    a.finite_spectrum A b hm hε hε2 hη hη2 hf⟩

open Filter
open scoped Topology

/-- Any fixed two errors below one half require only a finite height.
The height depends on the errors alone. -/
theorem eventually_finiteBound_pos (hε2 : 2 * ε < 1) (hη2 : 2 * η < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < finiteBound (n + 1) ε η := by
  have ht : Tendsto (fun n : ℕ ↦ Plaquette.threshold (n + 1)) atTop (𝓝 0) := by
    have h := Plaquette.tendsto_threshold.mul
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    refine h.congr fun n ↦ ?_
    field_simp
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually_lt_const (mul_pos (sub_pos.mpr hη2) (sub_pos.mpr hε2))] with n hn h
  exact finiteBound_pos (by omega) h

omit [Fintype V] [DecidableRel Γ.Adj] [LinearOrder V] in
theorem grid_eq_patch : a.grid b = a.patch (fun i ↦ b.restrict (a.strip_subset i)) := by
  funext i
  ext v
  simp only [grid, tile, rect, patch, strip, restrict, mem_filter]
  grind

omit [Fintype V] [DecidableRel Γ.Adj] [LinearOrder V] in
private lemma contained {F : Finset V} (hFD : F ⊆ D) (hne : F.Nonempty)
    (h : ∀ v ∈ F, ∀ u ∈ F, a.index v ≤ a.index u + 1) :
    ∃ i : Fin (n + 1), F ⊆ a.strip i := by
  obtain ⟨u, hu, hm⟩ := exists_min_image F a.index hne
  refine ⟨⟨min n (a.index u), by omega⟩, fun v hv ↦ ?_⟩
  refine mem_filter.mpr ⟨hFD hv, ?_⟩
  have := a.bounded v (hFD hv)
  have := h v hv u hu
  have := hm v hv
  dsimp
  omega

omit [Fintype V] [DecidableRel Γ.Adj] [LinearOrder V] in
/-- Any nonempty support of coordinate diameter at most one lies in a patch. -/
theorem subset_grid {F : Finset V} (hFD : F ⊆ D) (hne : F.Nonempty)
    (h : ∀ v ∈ F, ∀ u ∈ F, a.index v ≤ a.index u + 1 ∧ b.index v ≤ b.index u + 1) :
    ∃ i, F ⊆ a.grid b i := by
  obtain ⟨i, hi⟩ := a.contained hFD hne fun v hv u hu ↦ (h v hv u hu).1
  obtain ⟨j, hj⟩ := b.contained hFD hne fun v hv u hu ↦ (h v hv u hu).2
  refine ⟨(i, j), fun v hv ↦ ?_⟩
  have h₁ := (mem_filter.mp (hi hv)).2
  have h₂ := (mem_filter.mp (hj hv)).2
  refine mem_filter.mpr ⟨hFD hv, ?_⟩
  dsimp
  omega

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- In particular every internal edge belongs to a patch. -/
theorem covers_edge {v u : V} (hv : v ∈ D) (hu : u ∈ D) (h : Γ.Adj v u) :
    ∃ i, {v, u} ⊆ a.grid b i := by
  refine a.subset_grid b (F := {v, u}) (by simp [insert_subset_iff, hv, hu])
    (by simp) ?_
  simp only [mem_insert, mem_singleton]
  rintro x (rfl | rfl) y (rfl | rfl)
  · simp
  · exact ⟨a.step _ hv _ hu h, b.step _ hv _ hu h⟩
  · exact ⟨a.step _ hu _ hv h.symm, b.step _ hu _ hv h.symm⟩
  · simp

variable {ι : Type*} [Fintype ι] (S : ι → Finset V)

/-- **Original parent gap from bounded rectangles.** The nonempty interaction
supports in `D` must lie in individual tiles. Each tile restriction must
dominate its canonical penalty times `γ`. Only the open spaces on the tiles
need to be known, even if the complete ground space is degenerate. -/
theorem finite_bulk_gap (H : Interaction (fun _ : V ↦ Fin d) S)
    (hne : a.gridGround A b ≠ ⊥) (hs : ∀ i, (S i).Nonempty)
    (hp : ∀ i, (H.term i).PosSemidef) (hc : ∀ i, S i ⊆ D → ∃ j, S i ⊆ a.grid b j)
    (hk : ∀ i, ground A (S i) ≤ groundSpace (H.term i) 0)
    (hm : 2 ≤ m) (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hη : 0 ≤ η) (hη2 : 2 * η < 1)
    (hf : a.HasBoxes A b m ε η) (h : Plaquette.threshold m < (1 - 2 * η) * (1 - 2 * ε))
    {γ : ℝ} (hγ : 0 < γ) (hpatch : ∀ i, (γ : ℂ) • penalty A (a.grid b i) ≤
      localSum S (fun k ↦ toEuclideanLin (H.term k)) (a.grid b i)) :
    let H' := ∑ i with S i ⊆ D, H.term i
    groundSpace H' 0 = a.gridGround A b ∧ IsGapped H' 0 (γ / 4 * finiteBound m ε η) := by
  apply gap_of_projection_le hne _
    (mul_pos (div_pos hγ (by norm_num)) (finiteBound_pos hm h))
  · rw [map_sum, Complex.ofReal_mul, mul_smul]
    have h₁ := a.finite_comparison A b hm hε hε2 hη hη2 hf
    rw [grid_eq_patch] at hpatch h₁
    exact a.patch_transfer A S _ _ hs (fun i ↦ Matrix.isPositive_toEuclideanLin_iff.mpr (hp i))
      hγ.le hpatch h₁
  · rw [groundSpace_zero, map_sum]
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.sum_apply]
    refine sum_eq_zero fun i hi ↦ ?_
    obtain ⟨j, hj⟩ := hc i (mem_filter.mp hi).2
    have hw : v ∈ ground A (a.grid b j) := (iInf_le (fun t ↦ ground A (a.grid b t)) j) hv
    have hv' := hk i (ground_antitone A hj hw)
    rwa [groundSpace_zero, LinearMap.mem_ker] at hv'

/-- Any nonzero closed PEPS certifies nonempty ground space on every
subregion, even if both the state and the interaction are inhomogeneous. -/
theorem gridGround_ne_bot (hA : stateCoeff A ≠ 0) : a.gridGround A b ≠ ⊥ := by
  have hx : WithLp.toLp 2 (stateCoeff A) ∈ ground A univ := by
    have h := Submodule.mem_span_singleton_self (R := ℂ) (stateCoeff A)
    rw [← ker_place_univ_canonical A] at h
    simpa [ground, LinearMap.mem_ker, toEuclideanLin, toLpLin] using h
  have hv := a.ground_le_gridGround A b (ground_antitone A (subset_univ D) hx)
  intro hz
  rw [hz, Submodule.mem_bot] at hv
  exact hA (congrArg WithLp.ofLp hv)

/-- If all full internal columns pass the linear test, the bounded
row tests give the entire open space of the union. -/
theorem gridGround_eq_of_splits (hc : a.HasSplittings A)
    (hf : ∀ x y, x ≤ n → y < r →
      (Triplet.ofPair (a.tile b x y) (a.tile b x (y + 1))).Splits A) :
    a.gridGround A b = ground A D := by
  have he (i : Fin (n + 1)) (j : ℕ) :
      (b.restrict (a.strip_subset i)).strip j = a.tile b i j := by
    ext v
    simp only [strip, restrict, tile, rect, mem_filter]
    grind
  rw [gridGround, iInf_prod, ← a.intersection_of_splits A hc]
  refine iInf_congr fun i ↦ ?_
  have h : (b.restrict (a.strip_subset i)).HasSplittings A := by
    intro j hj
    rw [he, he]
    exact hf _ _ (Nat.le_of_lt_succ i.isLt) hj
  simpa only [he, grid] using! (b.restrict (a.strip_subset i)).intersection_of_splits A h

/-- Injectivity on the one-by-two middle blocks of the shortest column
tests. There is no such condition on the first and last columns. -/
def InjectiveSeams : Prop :=
  ∀ k < n, ∀ j : Fin (r + 1),
    RegionBlockedTensorInjective A (a.tile b k j ∩ a.tile b (k + 1) j)

/-- Each complete internal column is a union of the short injective overlaps. -/
theorem splits_of_injectiveSeams (hpos : ∀ e, 0 < A.bondDim e) (hinj : a.InjectiveSeams A b) :
    a.HasSplittings A := by
  intro k hk
  apply Triplet.splits_of_injective
  apply openRegionMap_injective_of_regionBlockedTensorInjective
  let B := fun j : Fin (r + 1) ↦ a.tile b k j ∩ a.tile b (k + 1) j
  have he : (Triplet.ofPair (a.strip k) (a.strip (k + 1))).Y = univ.biUnion B := by
    ext v
    rw [mem_biUnion]
    simp only [Triplet.ofPair, strip, mem_inter, mem_filter, mem_univ, true_and, B, tile, rect]
    constructor
    · intro hv
      have := b.bounded v hv.1.1
      refine ⟨⟨min r (b.index v), by omega⟩, ?_⟩
      dsimp
      grind
    · rintro ⟨j, hj⟩
      grind
  rw [he]
  exact regionBlockedTensorInjective_biUnion_overlap univ_nonempty B
    (fun j _ ↦ hinj k hk j) hpos

omit [NeZero m] in
/-- **The open ground space from bounded tests.** No arbitrarily tall
overlap needs a singular-value estimate, even implicitly in the gap bound. -/
theorem gridGround_eq_of_injectiveSeams (hpos : ∀ e, 0 < A.bondDim e)
    (hinj : a.InjectiveSeams A b)
    (hf : a.HasBoxes A b m ε η) : a.gridGround A b = ground A D :=
  a.gridGround_eq_of_splits A b (a.splits_of_injectiveSeams A b hpos hinj)
    (fun i j hi hj ↦ (hf.2 i j hi hj).splits)

variable (a : StripCover Γ univ n) (b : StripCover Γ univ r)

/-- **Unique ground state and gap from finite windows.** Only the short
column overlaps require injectivity. The outer tensors may be singular. -/
theorem finite_unique_gap (hA : stateCoeff A ≠ 0) (hinj : a.InjectiveSeams A b)
    (hm : 2 ≤ m) (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hη : 0 ≤ η) (hη2 : 2 * η < 1)
    (hf : a.HasBoxes A b m ε η) (h : Plaquette.threshold m < (1 - 2 * η) * (1 - 2 * ε)) :
    let R := a.grid b
    let H := (Interaction.ofPlace (X := fun _ ↦ Fin d) R
      (fun i ↦ canonicalRegionParentInteraction A (R i))).hamiltonian
    H.mulVecLin.ker = Submodule.span ℂ {stateCoeff A} ∧
      IsGapped H 0 (finiteBound m ε η) := by
  apply isGapped_of_penalty_le A hA _ (finiteBound_pos hm h)
  · have hle := a.finite_comparison A b hm hε hε2 hη hη2 hf
    have he := a.gridGround_eq_of_injectiveSeams A b (bondDim_pos_of_stateCoeff_ne_zero A hA)
      hinj hf
    have hq : (ground A univ)ᗮ.starProjection.toLinearMap = penalty A univ :=
      LinearMap.ext (ground_orthogonal_projection A _)
    rw [he, hq] at hle
    simpa only [Interaction.hamiltonian_ofPlace, map_sum] using! hle
  · rw [ker_hamiltonian_ofPlace A _ _ (fun _ ↦ isRegionParentInteraction_canonical A _)]
    exact stateCoeff_mem_regionParentGroundSpace A _

end TNLean.PEPS.Overlap.StripCover

namespace TNLean.PEPS.Overlap.Square

variable {a b w d m : ℕ} (hw : 0 < w)

/-- **A bounded boundary test on the open square lattice.** The patch
Hamiltonian is exactly the one in `Square.gap`. Only finite arrays of
cells are tested. The gap here is above all ground states. -/
theorem finite_gap [NeZero m] (Ψ : Tensor (squareLatticeGraph a b) d)
    (hΨ : stateCoeff Ψ ≠ 0) (hm : 2 ≤ m) {ε η : ℝ}
    (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hη : 0 ≤ η) (hη2 : 2 * η < 1)
    (hf : (vertical a b w hw).HasBoxes Ψ (across a b w hw) m ε η) :
    let R := patches a b w hw
    let H := (Interaction.ofPlace (X := fun _ ↦ Fin d) R
      (fun i ↦ canonicalRegionParentInteraction Ψ (R i))).hamiltonian
    IsGapped H 0 (StripCover.finiteBound m ε η) := by
  have h := ((vertical a b w hw).finite_gap Ψ (across a b w hw)
    (StripCover.gridGround_ne_bot Ψ _ _ hΨ) hm hε hε2 hη hη2 hf).2
  rw [StripCover.grid_eq_patch] at h
  exact h

end TNLean.PEPS.Overlap.Square
