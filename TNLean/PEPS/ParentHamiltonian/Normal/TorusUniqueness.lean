/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Torus.Window.WindowComplement
public import TNLean.PEPS.ParentHamiltonian.Normal.CyclicClosure
public import TNLean.PEPS.ParentHamiltonian.Normal.OpenBoundaryUniqueness

/-!
# Unique ground state of a normal PEPS on the torus

Let every cyclic \(H\times K\) rectangle of an \(N_1\times N_2\) torus be injective, with
\(N_1\ge H+1\) and \(N_2\ge K+1\). The parent interactions on the \((H+1)\times K\) and
\(H\times(K+1)\) rectangles then have the PEPS as their only common ground state
(`IsNormalTorusArcWindowPEPS.regionParentGroundSpace_eq_span`,
`IsNormalTorusArcWindowPEPS.ker_hamiltonian_eq_span`). No translation invariance is assumed.

The conditions are first extended to \((H+1)\times(K+1)\) rectangles, then to bands of width
\(H+1\) that wind around the torus, and finally to the whole torus. The two closing steps use
`satisfiesRegionCondition_of_levels`.

Source: CPGSV21, arXiv:2011.12127, Theorem `thm:4:unique-gs-L0_plus_1`, second part, lines
2087--2095. The source leaves the two-dimensional argument, including the closing of the boundaries,
to the reader; the reconstruction and the conventions below are recorded in
`docs/paper-gaps/cpgsv21_normal_range_reduction.tex`.

Two conventions matter only for the smallest tori. The ground space of a region contracts all bonds
inside it, so a rectangle as long as the period contains the bonds that wind around the torus. The
source uses blocks with open ends. For \(N_1\ge H+2\) and \(N_2\ge K+2\) the two readings agree; the
theorem for blocks with open ends and all periods from three on is
`IsNormalTorusArcWindowPEPS.ker_openedHamiltonian_eq_span` in
`TNLean.PEPS.ParentHamiltonian.Normal.TorusOpenedUniqueness`. For period two the torus graph is
simple, and two neighbouring sites are joined by one bond, not by two.
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean.PEPS

variable {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {H K d : ℕ}

/-- Coordinates of the torus with a given base vertex. -/
def torusChart (s : TorusVertex N₁ N₂) (p : ℕ × ℕ) : TorusVertex N₁ N₂ :=
  (s.1 + p.1, s.2 + p.2)

private theorem natCast_eq_iff {N : ℕ} [NeZero N] {i j : ℕ} (hi : i < N) (hj : j < N) :
    (i : ZMod N) = j ↔ i = j := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

/-- The coordinates of one period are distinct. -/
theorem torusChart_injOn (s : TorusVertex N₁ N₂) :
    Set.InjOn (torusChart s) (gridBox 0 0 N₁ N₂) := by
  intro p hp q hq h
  rw [Finset.mem_coe, mem_gridBox] at hp hq
  have h₁ := (natCast_eq_iff (by omega) (by omega)).mp (add_left_cancel (congrArg Prod.fst h))
  have h₂ := (natCast_eq_iff (by omega) (by omega)).mp (add_left_cancel (congrArg Prod.snd h))
  exact Prod.ext h₁ h₂

/-- Rectangles in coordinates are cyclic rectangles of the torus. -/
theorem image_torusChart_gridBox (s : TorusVertex N₁ N₂) {x y a b : ℕ} (ha : a ≤ N₁)
    (hb : b ≤ N₂) :
    (gridBox x y a b).image (torusChart s) = torusArcRectangle (torusChart s (x, y)) a b := by
  ext v
  simp only [Finset.mem_image, mem_gridBox, mem_torusArcRectangle]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have e₁ : (torusChart s p).1 - (torusChart s (x, y)).1 = ((p.1 - x : ℕ) : ZMod N₁) := by
      rw [Nat.cast_sub (by omega)]; simp [torusChart]
    have e₂ : (torusChart s p).2 - (torusChart s (x, y)).2 = ((p.2 - y : ℕ) : ZMod N₂) := by
      rw [Nat.cast_sub (by omega)]; simp [torusChart]
    rw [e₁, e₂, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
    omega
  · intro h
    refine ⟨(x + (v.1 - (torusChart s (x, y)).1).val, y + (v.2 - (torusChart s (x, y)).2).val),
      by omega, ?_⟩
    refine Prod.ext ?_ ?_ <;> simp [torusChart, ← add_assoc]

variable [Fact (1 < N₁)] [Fact (1 < N₂)]

/-- One period in both directions is a grid chart. -/
theorem isGridChart_torusChart (s : TorusVertex N₁ N₂) :
    IsGridChart (torusGraph N₁ N₂) (torusChart s) N₁ N₂ := by
  refine ⟨torusChart_injOn s, fun p hp q hq h => ?_⟩
  rw [mem_gridBox] at hp hq
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inr ((natCast_eq_iff (by omega) (by omega)).mp (add_left_cancel h))
  · exact Or.inl ((natCast_eq_iff (by omega) (by omega)).mp (add_left_cancel h))

private theorem le_succ_of_natCast {N : ℕ} [NeZero N] (c : ZMod N) {i j : ℕ} (hi : i < N - 1)
    (hj : j < N - 1) (h : c + (i : ZMod N) + 1 = c + j ∨ c + (j : ZMod N) + 1 = c + i) :
    i ≤ j + 1 := by
  rcases h with h | h
  · rw [add_assoc] at h
    have := (natCast_eq_iff (N := N) (i := i + 1) (j := j) (by omega) (by omega)).mp
      (by push_cast; exact add_left_cancel h)
    omega
  · rw [add_assoc] at h
    have := (natCast_eq_iff (N := N) (i := j + 1) (j := i) (by omega) (by omega)).mp
      (by push_cast; exact add_left_cancel h)
    omega

omit [NeZero N₂] in
/-- Without the last column, neighbouring sites have columns differing by at most one. -/
theorem torusChart_fst_le_succ (s : TorusVertex N₁ N₂) : ∀ p ∈ gridBox 0 0 (N₁ - 1) N₂,
    ∀ q ∈ gridBox 0 0 (N₁ - 1) N₂, (torusGraph N₁ N₂).Adj (torusChart s p) (torusChart s q) →
    p.1 ≤ q.1 + 1 := by
  intro p hp q hq h
  rw [mem_gridBox] at hp hq
  rcases h with ⟨_, h⟩ | ⟨h, _⟩
  · exact le_succ_of_natCast s.1 (by omega) (by omega) h
  · have := (natCast_eq_iff (by omega) (by omega)).mp (add_left_cancel h)
    omega

omit [NeZero N₁] in
/-- Without the last row, neighbouring sites have rows differing by at most one. -/
theorem torusChart_snd_le_succ (s : TorusVertex N₁ N₂) : ∀ p ∈ gridBox 0 0 N₁ (N₂ - 1),
    ∀ q ∈ gridBox 0 0 N₁ (N₂ - 1), (torusGraph N₁ N₂).Adj (torusChart s p) (torusChart s q) →
    p.2 ≤ q.2 + 1 := by
  intro p hp q hq h
  rw [mem_gridBox] at hp hq
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · have := (natCast_eq_iff (by omega) (by omega)).mp (add_left_cancel h)
    omega
  · exact le_succ_of_natCast s.2 (by omega) (by omega) h

/-! ### Closing a band around the torus -/

/-- The representative of a shifted residue. -/
theorem torus_val_sub_natCast {N : ℕ} [NeZero N] (x : ZMod N) {j : ℕ} (hj : j ≤ N) :
    (x - (j : ZMod N)).val = if j ≤ x.val then x.val - j else x.val + N - j := by
  have hx := x.val_lt
  have hx' : ((x.val : ℕ) : ZMod N) = x := ZMod.natCast_zmod_val x
  split_ifs with h
  · rw [← ZMod.val_natCast_of_lt (show x.val - j < N by omega), Nat.cast_sub h, hx']
  · rw [← ZMod.val_natCast_of_lt (show x.val + N - j < N by omega), Nat.cast_sub (by omega),
      Nat.cast_add, hx', ZMod.natCast_self, add_zero]

variable {A : Tensor (torusGraph N₁ N₂) d} {ψ : (TorusVertex N₁ N₂ → Fin d) → ℂ}

/-- The conditions of the cyclic \((H+1)\times K\) and \(H\times(K+1)\) rectangles imply those of
the cyclic \((H+1)\times(K+1)\) rectangles. -/
theorem IsNormalTorusArcWindowPEPS.satisfiesRegionCondition_arcRectangle_succ
    (hA : IsNormalTorusArcWindowPEPS H K A) (hH : 0 < H) (hK : 0 < K)
    (h₁ : ∀ s, SatisfiesRegionCondition A (torusArcRectangle s (H + 1) K) ψ)
    (h₂ : ∀ s, SatisfiesRegionCondition A (torusArcRectangle s H (K + 1)) ψ)
    (hN₁ : H + 1 ≤ N₁) (hN₂ : K + 1 ≤ N₂) (s : TorusVertex N₁ N₂) :
    SatisfiesRegionCondition A (torusArcRectangle s (H + 1) (K + 1)) ψ := by
  have h := (isGridChart_torusChart s).corner (A := A) (ψ := ψ)
    (x := 0) (y := 0) hA.bondDim_pos hH hK
    (fun x y hx hy => by
      rw [image_torusChart_gridBox s (by omega) (by omega)]; exact hA.arcWindow_injective _)
    (fun x y hx hy => by rw [image_torusChart_gridBox s (by omega) (by omega)]; exact h₁ _)
    (fun x y hx hy => by rw [image_torusChart_gridBox s (by omega) (by omega)]; exact h₂ _)
    (by omega) (by omega)
  rw [image_torusChart_gridBox s (by omega) (by omega)] at h
  simpa [torusChart] using h


/-- Closing a vertical band: the condition of all \(a\times(N_2-1)\) rectangles implies that of
the full bands of width \(a\). -/
theorem IsNormalTorusArcWindowPEPS.close_up (hA : IsNormalTorusArcWindowPEPS H K A)
    (hH : 0 < H) (hK : 0 < K) {a : ℕ} (ha : H ≤ a) (ha' : a ≤ N₁) (hN₂ : K + 2 ≤ N₂)
    (h : ∀ s, SatisfiesRegionCondition A (torusArcRectangle s a (N₂ - 1)) ψ)
    (s : TorusVertex N₁ N₂) : SatisfiesRegionCondition A (torusArcRectangle s a N₂) ψ := by
  have hI : ∀ s b, K ≤ b → b ≤ N₂ → RegionBlockedTensorInjective A (torusArcRectangle s a b) :=
    fun s b hb hb' => hA.arcRectangle_injective
      (regionInjectivityUnionClosure_of_overlap A hA.bondDim_pos) hH hK ha hb ha' hb'
  have hsub : ∀ (v : TorusVertex N₁ N₂) (j : ℕ), v.2 - (s.2 + j) = v.2 - s.2 - j :=
    fun v j => (sub_sub _ _ _).symm
  refine satisfiesRegionCondition_of_levels (c := fun v => (v.2 - s.2).val) hA.bondDim_pos
    (N := N₂) (by omega) (fun v _ => ZMod.val_lt _) (fun k hk => ?_) (fun k hk => ?_) ?_ ?_
  · convert h (s.1, s.2 + (k + 1 : ℕ)) using 1
    ext v
    have := (v.2 - s.2).val_lt
    simp only [Finset.mem_filter, mem_torusArcRectangle, hsub, torus_val_sub_natCast _ hk]
    split_ifs <;> omega
  · convert hI (s.1, s.2 + (k + 2 : ℕ)) (N₂ - 2) (by omega) (by omega) using 1
    ext v
    have := (v.2 - s.2).val_lt
    simp only [Finset.mem_filter, mem_torusArcRectangle, hsub,
      torus_val_sub_natCast _ (show k + 2 ≤ N₂ by omega)]
    split_ifs <;> omega
  · convert hI (s.1, s.2 + (1 : ℕ)) (N₂ - 2) (by omega) (by omega) using 1
    ext v
    have := (v.2 - s.2).val_lt
    simp only [levels, Finset.mem_filter, mem_torusArcRectangle, hsub,
      torus_val_sub_natCast _ (show 1 ≤ N₂ by omega)]
    split_ifs <;> omega
  · convert hI (s.1, s.2 + (1 : ℕ)) (N₂ - 1) (by omega) (by omega) using 1
    ext v
    have := (v.2 - s.2).val_lt
    simp only [levels, Finset.mem_filter, mem_torusArcRectangle, hsub,
      torus_val_sub_natCast _ (show 1 ≤ N₂ by omega)]
    split_ifs <;> omega

/-- Closing a horizontal band: the condition of all \((N_1-1)\times b\) rectangles implies that of
the full bands of height \(b\). -/
theorem IsNormalTorusArcWindowPEPS.close_right (hA : IsNormalTorusArcWindowPEPS H K A)
    (hH : 0 < H) (hK : 0 < K) {b : ℕ} (hb : K ≤ b) (hb' : b ≤ N₂) (hN₁ : H + 2 ≤ N₁)
    (h : ∀ s, SatisfiesRegionCondition A (torusArcRectangle s (N₁ - 1) b) ψ)
    (s : TorusVertex N₁ N₂) : SatisfiesRegionCondition A (torusArcRectangle s N₁ b) ψ := by
  have hI : ∀ s a, H ≤ a → a ≤ N₁ → RegionBlockedTensorInjective A (torusArcRectangle s a b) :=
    fun s a ha ha' => hA.arcRectangle_injective
      (regionInjectivityUnionClosure_of_overlap A hA.bondDim_pos) hH hK ha hb ha' hb'
  have hsub : ∀ (v : TorusVertex N₁ N₂) (j : ℕ), v.1 - (s.1 + j) = v.1 - s.1 - j :=
    fun v j => (sub_sub _ _ _).symm
  refine satisfiesRegionCondition_of_levels (c := fun v => (v.1 - s.1).val) hA.bondDim_pos
    (N := N₁) (by omega) (fun v _ => ZMod.val_lt _) (fun k hk => ?_) (fun k hk => ?_) ?_ ?_
  · convert h (s.1 + (k + 1 : ℕ), s.2) using 1
    ext v
    have := (v.1 - s.1).val_lt
    simp only [Finset.mem_filter, mem_torusArcRectangle, hsub, torus_val_sub_natCast _ hk]
    split_ifs <;> omega
  · convert hI (s.1 + (k + 2 : ℕ), s.2) (N₁ - 2) (by omega) (by omega) using 1
    ext v
    have := (v.1 - s.1).val_lt
    simp only [Finset.mem_filter, mem_torusArcRectangle, hsub,
      torus_val_sub_natCast _ (show k + 2 ≤ N₁ by omega)]
    split_ifs <;> omega
  · convert hI (s.1 + (1 : ℕ), s.2) (N₁ - 2) (by omega) (by omega) using 1
    ext v
    have := (v.1 - s.1).val_lt
    simp only [levels, Finset.mem_filter, mem_torusArcRectangle, hsub,
      torus_val_sub_natCast _ (show 1 ≤ N₁ by omega)]
    split_ifs <;> omega
  · convert hI (s.1 + (1 : ℕ), s.2) (N₁ - 1) (by omega) (by omega) using 1
    ext v
    have := (v.1 - s.1).val_lt
    simp only [levels, Finset.mem_filter, mem_torusArcRectangle, hsub,
      torus_val_sub_natCast _ (show 1 ≤ N₁ by omega)]
    split_ifs <;> omega

/-- The conditions of the cyclic \((H+1)\times K\) and \(H\times(K+1)\) rectangles imply the
condition of the whole torus. -/
theorem IsNormalTorusArcWindowPEPS.satisfiesRegionCondition_univ
    (hA : IsNormalTorusArcWindowPEPS H K A) (hH : 0 < H) (hK : 0 < K)
    (h₁ : ∀ s, SatisfiesRegionCondition A (torusArcRectangle s (H + 1) K) ψ)
    (h₂ : ∀ s, SatisfiesRegionCondition A (torusArcRectangle s H (K + 1)) ψ)
    (hN₁ : H + 1 ≤ N₁) (hN₂ : K + 1 ≤ N₂) : SatisfiesRegionCondition A Finset.univ ψ := by
  have hI : ∀ s a b, H ≤ a → a ≤ N₁ → K ≤ b → b ≤ N₂ →
      RegionBlockedTensorInjective A (torusArcRectangle s a b) :=
    fun s a b ha ha' hb hb' => hA.arcRectangle_injective
      (regionInjectivityUnionClosure_of_overlap A hA.bondDim_pos) hH hK ha hb ha' hb'
  have hbase : ∀ s, torusChart (N₁ := N₁) (N₂ := N₂) s (0, 0) = s := fun s => by
    simp [torusChart]
  -- bands of width `H + 1` around the vertical direction
  have hband : ∀ s, SatisfiesRegionCondition A (torusArcRectangle s (H + 1) N₂) ψ := by
    have hcorner := hA.satisfiesRegionCondition_arcRectangle_succ hH hK h₁ h₂ hN₁ hN₂
    rcases Nat.eq_or_lt_of_le hN₂ with h | hlt
    · rwa [h] at hcorner
    refine hA.close_up hH hK (Nat.le_succ H) hN₁ hlt fun s => ?_
    have h := ((isGridChart_torusChart s).mono le_rfl (Nat.sub_le N₂ 1)).grow_up (A := A) (ψ := ψ)
      (x := 0) (y := 0) (a := H + 1) (b := K) (b' := N₂ - 1) (torusChart_snd_le_succ s)
      hA.bondDim_pos (by omega)
      (fun y b hb hy => by
        rw [image_torusChart_gridBox s hN₁ (by omega)]
        exact hI _ _ _ (Nat.le_succ H) hN₁ hb (by omega))
      hK (fun y hy => by rw [image_torusChart_gridBox s hN₁ hN₂]; exact hcorner _) (by omega)
      (by omega)
    rwa [image_torusChart_gridBox s hN₁ (by omega), hbase s] at h
  have huniv : torusArcRectangle (0 : TorusVertex N₁ N₂) N₁ N₂ = Finset.univ := by
    ext v; simp [ZMod.val_lt]
  rw [← huniv]
  rcases Nat.eq_or_lt_of_le hN₁ with h | hlt
  · have := hband 0
    rwa [h] at this
  refine hA.close_right hH hK (by omega) le_rfl hlt (fun s => ?_) 0
  have h := ((isGridChart_torusChart s).mono (Nat.sub_le N₁ 1) le_rfl).grow_right (A := A) (ψ := ψ)
    (x := 0) (y := 0) (a := H) (b := N₂) (a' := N₁ - 1) (torusChart_fst_le_succ s)
    hA.bondDim_pos (by omega)
    (fun x a ha hx => by
      rw [image_torusChart_gridBox s (by omega) le_rfl]
      exact hI _ _ _ ha (by omega) (by omega) le_rfl)
    hH (fun x hx => by rw [image_torusChart_gridBox s hN₁ le_rfl]; exact hband _) (by omega)
    (by omega)
  rwa [image_torusChart_gridBox s (by omega) le_rfl, hbase s] at h

/-- **Unique ground state of a normal PEPS on the torus.** Let every cyclic \(H\times K\) rectangle
be injective, with \(N_1\ge H+1\) and \(N_2\ge K+1\), and let a family of regions contain all cyclic
\((H+1)\times K\) and \(H\times(K+1)\) rectangles. Then the common ground space of the regional
parent interactions is spanned by the PEPS, which is nonzero.

Source: CPGSV21, arXiv:2011.12127, Theorem `thm:4:unique-gs-L0_plus_1`, second part, lines
2087--2095. -/
theorem IsNormalTorusArcWindowPEPS.regionParentGroundSpace_eq_span
    (hA : IsNormalTorusArcWindowPEPS H K A) (hH : 0 < H) (hK : 0 < K) (hN₁ : H + 1 ≤ N₁)
    (hN₂ : K + 1 ≤ N₂) {ι : Type*} (R : ι → Finset (TorusVertex N₁ N₂))
    (h₁ : ∀ s, ∃ i, R i = torusArcRectangle s (H + 1) K)
    (h₂ : ∀ s, ∃ i, R i = torusArcRectangle s H (K + 1)) :
    regionParentGroundSpace A R = Submodule.span ℂ {stateCoeff A} ∧ stateCoeff A ≠ 0 := by
  constructor
  · refine regionParentGroundSpace_eq_span_of_univ R fun ψ hψ => ?_
    rw [mem_regionParentGroundSpace_iff] at hψ
    refine hA.satisfiesRegionCondition_univ hH hK (fun s => ?_) (fun s => ?_) hN₁ hN₂
    · obtain ⟨i, hi⟩ := h₁ s; exact hi ▸ hψ i
    · obtain ⟨i, hi⟩ := h₂ s; exact hi ▸ hψ i
  · have huniv : torusArcRectangle (0 : TorusVertex N₁ N₂) N₁ N₂ = Finset.univ := by
      ext v; simp [ZMod.val_lt]
    refine stateCoeff_ne_zero_of_injective_univ (huniv ▸ hA.arcRectangle_injective
      (regionInjectivityUnionClosure_of_overlap A hA.bondDim_pos) hH hK (by omega) (by omega)
      le_rfl le_rfl)

/-- **Unique ground state of the parent Hamiltonian.** The Hamiltonian that sums, over all cyclic
\((H+1)\times K\) and \(H\times(K+1)\) rectangles, positive interactions with the regional ground
spaces as kernels has the PEPS as its only ground state of energy zero.

Source: CPGSV21, arXiv:2011.12127, Theorem `thm:4:unique-gs-L0_plus_1`, second part, lines
2087--2095. -/
theorem IsNormalTorusArcWindowPEPS.ker_hamiltonian_eq_span
    (hA : IsNormalTorusArcWindowPEPS H K A) (hH : 0 < H) (hK : 0 < K) (hN₁ : H + 1 ≤ N₁)
    (hN₂ : K + 1 ≤ N₂) {ι : Type*} [Fintype ι] (R : ι → Finset (TorusVertex N₁ N₂))
    (h₁ : ∀ s, ∃ i, R i = torusArcRectangle s (H + 1) K)
    (h₂ : ∀ s, ∃ i, R i = torusArcRectangle s H (K + 1))
    (h : (i : ι) → Matrix (RegionPhysicalConfig (d := d) (R i))
      (RegionPhysicalConfig (d := d) (R i)) ℂ)
    (hh : ∀ i, IsRegionParentInteraction A (R i) (h i)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) R h).hamiltonian).ker =
        Submodule.span ℂ {stateCoeff A} ∧ stateCoeff A ≠ 0 := by
  rw [ker_hamiltonian_ofPlace A R h hh]
  exact hA.regionParentGroundSpace_eq_span hH hK hN₁ hN₂ R h₁ h₂

end TNLean.PEPS
