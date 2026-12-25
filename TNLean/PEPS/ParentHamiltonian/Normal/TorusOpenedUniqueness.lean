/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Normal.TorusUniqueness
public import TNLean.PEPS.ParentHamiltonian.Normal.OpenedRegion
import TNLean.PEPS.ParentHamiltonian.Normal.CyclicSeam

/-!
# Unique ground state on the torus: interactions with open ends

Let every cyclic \(H\times K\) rectangle of an \(N_1\times N_2\) torus be injective, with
\(N_1\ge\max(H+1,3)\) and \(N_2\ge\max(K+1,3)\). The parent interactions of the source on the
\((H+1)\times K\) and \(H\times(K+1)\) rectangles have the PEPS as their only common ground state
(`IsNormalTorusArcWindowPEPS.ker_openedHamiltonian_eq_span`). No translation invariance is assumed.

The local ground spaces are those of the blocks with open ends. They differ from the spaces used in
`TNLean.PEPS.ParentHamiltonian.Normal.TorusUniqueness` only when a rectangle is as long as the
period, \(N_1=H+1\) or \(N_2=K+1\). In that case the bonds between the last and the first column (or
row) are cut open, and there is one interaction for each position of the cut. These interactions
impose weaker conditions than those with the winding bonds contracted, and the two families of
conditions together are equivalent by `satisfiesRegionCondition_of_seams`.

For period two the torus graph has one bond between neighbouring columns, whereas the square lattice
of the source has two. The periods are therefore at least three here.

Source: CPGSV21, arXiv:2011.12127, Theorem `thm:4:unique-gs-L0_plus_1`, second part, lines
2087--2095. See `docs/paper-gaps/cpgsv21_normal_range_reduction.tex`.
-/

@[expose] public section

open ManyBody (Edge)

open scoped ComplexOrder Matrix

namespace TNLean.PEPS

variable {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] [Fact (1 < N₁)] [Fact (1 < N₂)] {H K d : ℕ}

/-- The bonds of a cyclic rectangle that join its last column to its first column across the period.
There are none unless the rectangle is as wide as the torus. -/
def horizontalWindowSeam (s : TorusVertex N₁ N₂) (a b : ℕ) : Set (Edge (torusGraph N₁ N₂)) :=
  {e | ∃ v w, (e.val.1 = v ∧ e.val.2 = w ∨ e.val.1 = w ∧ e.val.2 = v) ∧
    v ∈ torusArcRectangle s a b ∧ w ∈ torusArcRectangle s a b ∧ w.1 = s.1 ∧ v.1 + 1 = s.1 ∧
      v.2 = w.2}

/-- The bonds of a cyclic rectangle that join its last row to its first row across the period. There
are none unless the rectangle is as high as the torus. -/
def verticalWindowSeam (s : TorusVertex N₁ N₂) (a b : ℕ) : Set (Edge (torusGraph N₁ N₂)) :=
  {e | ∃ v w, (e.val.1 = v ∧ e.val.2 = w ∨ e.val.1 = w ∧ e.val.2 = v) ∧
    v ∈ torusArcRectangle s a b ∧ w ∈ torusArcRectangle s a b ∧ w.2 = s.2 ∧ v.2 + 1 = s.2 ∧
      v.1 = w.1}

private theorem val_sub_of_add_one_eq {N : ℕ} [NeZero N] {x s : ZMod N} (h : x + 1 = s) :
    (x - s).val = N - 1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have : x - s = ((N - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub hN, ZMod.natCast_self, ← h]; ring
  rw [this, ZMod.val_natCast_of_lt (by omega)]

/-- A rectangle narrower than the torus has no bonds across the period. -/
theorem horizontalWindowSeam_eq_empty (s : TorusVertex N₁ N₂) {a : ℕ} (ha : a < N₁) (b : ℕ) :
    horizontalWindowSeam s a b = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro e ⟨v, w, -, hv, -, -, h, -⟩
  rw [mem_torusArcRectangle, val_sub_of_add_one_eq h] at hv
  omega

/-- A rectangle lower than the torus has no bonds across the period. -/
theorem verticalWindowSeam_eq_empty (s : TorusVertex N₁ N₂) (a : ℕ) {b : ℕ} (hb : b < N₂) :
    verticalWindowSeam s a b = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro e ⟨v, w, -, hv, -, -, h, -⟩
  rw [mem_torusArcRectangle, val_sub_of_add_one_eq h] at hv
  omega

private theorem val_succ {N : ℕ} [NeZero N] {x y s : ZMod N} (h : x + 1 = y) :
    (x - s).val + 1 = (y - s).val ∨ ((y - s).val = 0 ∧ (x - s).val + 1 = N) := by
  have hy : y - s = (((x - s).val + 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, ← h]; ring
  have hx := (x - s).val_lt
  rcases Nat.lt_or_ge ((x - s).val + 1) N with h' | h'
  · exact Or.inl (by rw [hy, ZMod.val_natCast_of_lt h'])
  · have e : (x - s).val + 1 = N := by omega
    refine Or.inr ⟨?_, e⟩
    rw [hy, e, ZMod.natCast_self, ZMod.val_zero]

private theorem val_eq_iff {N : ℕ} [NeZero N] {x s : ZMod N} {k : ℕ} (hk : k < N) :
    (x - s).val = k ↔ x = s + k := by
  constructor
  · intro h
    rw [← h, ZMod.natCast_zmod_val]; ring
  · rintro rfl
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hk]

private theorem add_one_eq_iff {N : ℕ} [NeZero N] {x s : ZMod N} {k : ℕ} (hk : k < N) :
    x + 1 = s + k ↔ (x - s).val + 1 = k ∨ (k = 0 ∧ (x - s).val + 1 = N) := by
  have hx : x = s + ((x - s).val : ZMod N) := by rw [ZMod.natCast_zmod_val]; ring
  constructor
  · intro h
    have h' := val_succ (s := s) h
    rwa [(val_eq_iff hk).mpr rfl] at h'
  · rintro (h | ⟨rfl, h⟩)
    · conv_lhs => rw [hx]
      rw [← h, Nat.cast_add, Nat.cast_one, add_assoc]
    · conv_lhs => rw [hx]
      rw [add_assoc, ← Nat.cast_one (R := ZMod N), ← Nat.cast_add, h, ZMod.natCast_self,
        Nat.cast_zero]

/-- The supports of the parent interactions: all cyclic \((H+1)\times K\) and \(H\times(K+1)\)
rectangles. -/
def torusParentWindow (H K : ℕ) : TorusVertex N₁ N₂ ⊕ TorusVertex N₁ N₂ →
    Finset (TorusVertex N₁ N₂) :=
  Sum.elim (fun s => torusArcRectangle s (H + 1) K) fun s => torusArcRectangle s H (K + 1)

variable {A : Tensor (torusGraph N₁ N₂) d} {ψ : (TorusVertex N₁ N₂ → Fin d) → ℂ}

/-- The conditions of all \((H+1)\times b\) rectangles with open ends imply those with contracted
winding bonds. -/
theorem IsNormalTorusArcWindowPEPS.satisfiesRegionCondition_of_horizontal_opened
    (hA : IsNormalTorusArcWindowPEPS H K A) (hH : 0 < H) (hK : 0 < K) (hN₁ : H + 1 ≤ N₁)
    (h3 : 3 ≤ N₁) {b : ℕ} (hb : K ≤ b) (hb' : b ≤ N₂)
    (h : ∀ s, SatisfiesOpenedRegionCondition A (torusArcRectangle s (H + 1) b)
      (torusArcRectangle s 1 b) (horizontalWindowSeam s (H + 1) b) ψ)
    (s : TorusVertex N₁ N₂) : SatisfiesRegionCondition A (torusArcRectangle s (H + 1) b) ψ := by
  rcases Nat.lt_or_ge (H + 1) N₁ with hlt | hge
  · have h' := h s
    rw [horizontalWindowSeam_eq_empty s hlt] at h'
    refine h'.of_seam_eq_empty hA.bondDim_pos fun v hv => ?_
    rw [mem_torusArcRectangle] at hv ⊢
    omega
  have e : H + 1 = N₁ := le_antisymm hN₁ hge
  rw [e] at h ⊢
  have hW : ∀ k : ℕ,
      torusArcRectangle (s.1 + (k : ZMod N₁), s.2) N₁ b = torusArcRectangle s N₁ b := fun k => by
    ext v; simp [ZMod.val_lt]
  refine satisfiesRegionCondition_of_seams (c := fun v => (v.1 - s.1).val) (N := N₁)
    hA.bondDim_pos h3 (fun v _ => ZMod.val_lt _) (fun u v huv _ _ => ?_) (fun k hk => ?_)
    fun k hk => ?_
  · rcases huv with ⟨-, h' | h'⟩ | ⟨h', -⟩
    · have := val_succ (s := s.1) h'; omega
    · have := val_succ (s := s.1) h'; omega
    · exact Or.inl (by rw [h'])
  · have h' : RegionBlockedTensorInjective A
        (torusArcRectangle (s.1 + ((k + 1 : ℕ) : ZMod N₁), s.2) H b) :=
      hA.arcRectangle_injective (regionInjectivityUnionClosure_of_overlap A hA.bondDim_pos)
        hH hK le_rfl hb (by omega) hb'
    convert h' using 1
    ext v
    have := (v.1 - s.1).val_lt
    have e : v.1 - (s.1 + ((k + 1 : ℕ) : ZMod N₁)) = v.1 - s.1 - ((k + 1 : ℕ) : ZMod N₁) :=
      (sub_sub _ _ _).symm
    simp only [Finset.mem_filter, mem_torusArcRectangle, e, torus_val_sub_natCast _ hk]
    split_ifs <;> omega
  · have h' := h (s.1 + (k : ZMod N₁), s.2)
    rw [hW] at h'
    convert h' using 1
    · ext v
      have := (v.1 - s.1).val_lt
      simp only [levels, Finset.mem_filter, mem_torusArcRectangle, Nat.lt_one_iff, ZMod.val_eq_zero,
        sub_eq_zero, ← val_eq_iff hk]
      omega
    · ext e
      obtain ⟨⟨v, w⟩, hlt, hadj⟩ := e
      have hc : v.1 ≠ w.1 → v.2 = w.2 := fun hne => hadj.elim (fun h => h.1) fun h => (hne h.1).elim
      have hne : ∀ {x y : ZMod N₁}, x + 1 = y → x ≠ y := fun h h' => by
        simp [h'] at h
      simp only [levelSeam, horizontalWindowSeam, hW, Set.mem_ofPred_eq, val_eq_iff hk,
        ← add_one_eq_iff hk]
      constructor
      · rintro ⟨⟨hv, hw⟩, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
        · exact ⟨v, w, Or.inl ⟨rfl, rfl⟩, hv, hw, h₁, h₂, hc (h₁ ▸ hne h₂)⟩
        · exact ⟨w, v, Or.inr ⟨rfl, rfl⟩, hw, hv, h₁, h₂, (hc (h₁ ▸ (hne h₂).symm)).symm⟩
      · rintro ⟨v', w', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hv, hw, h₁, h₂, -⟩
        · exact ⟨⟨hv, hw⟩, Or.inl ⟨h₁, h₂⟩⟩
        · exact ⟨⟨hw, hv⟩, Or.inr ⟨h₁, h₂⟩⟩

/-- The conditions of all \(a\times(K+1)\) rectangles with open ends imply those with contracted
winding bonds. -/
theorem IsNormalTorusArcWindowPEPS.satisfiesRegionCondition_of_vertical_opened
    (hA : IsNormalTorusArcWindowPEPS H K A) (hH : 0 < H) (hK : 0 < K) (hN₂ : K + 1 ≤ N₂)
    (h3 : 3 ≤ N₂) {a : ℕ} (ha : H ≤ a) (ha' : a ≤ N₁)
    (h : ∀ s, SatisfiesOpenedRegionCondition A (torusArcRectangle s a (K + 1))
      (torusArcRectangle s a 1) (verticalWindowSeam s a (K + 1)) ψ)
    (s : TorusVertex N₁ N₂) : SatisfiesRegionCondition A (torusArcRectangle s a (K + 1)) ψ := by
  rcases Nat.lt_or_ge (K + 1) N₂ with hlt | hge
  · have h' := h s
    rw [verticalWindowSeam_eq_empty s a hlt] at h'
    refine h'.of_seam_eq_empty hA.bondDim_pos fun v hv => ?_
    rw [mem_torusArcRectangle] at hv ⊢
    omega
  have e : K + 1 = N₂ := le_antisymm hN₂ hge
  rw [e] at h ⊢
  have hW : ∀ k : ℕ, torusArcRectangle (s.1, s.2 + (k : ZMod N₂)) a N₂ = torusArcRectangle s a N₂ :=
    fun k => by ext v; simp [ZMod.val_lt]
  refine satisfiesRegionCondition_of_seams (c := fun v => (v.2 - s.2).val) (N := N₂)
    hA.bondDim_pos h3 (fun v _ => ZMod.val_lt _) (fun u v huv _ _ => ?_) (fun k hk => ?_)
    fun k hk => ?_
  · rcases huv with ⟨h', -⟩ | ⟨-, h' | h'⟩
    · exact Or.inl (by rw [h'])
    · have := val_succ (s := s.2) h'; omega
    · have := val_succ (s := s.2) h'; omega
  · have h' : RegionBlockedTensorInjective A
        (torusArcRectangle (s.1, s.2 + ((k + 1 : ℕ) : ZMod N₂)) a K) :=
      hA.arcRectangle_injective (regionInjectivityUnionClosure_of_overlap A hA.bondDim_pos)
        hH hK ha le_rfl ha' (by omega)
    convert h' using 1
    ext v
    have := (v.2 - s.2).val_lt
    have e : v.2 - (s.2 + ((k + 1 : ℕ) : ZMod N₂)) = v.2 - s.2 - ((k + 1 : ℕ) : ZMod N₂) :=
      (sub_sub _ _ _).symm
    simp only [Finset.mem_filter, mem_torusArcRectangle, e, torus_val_sub_natCast _ hk]
    split_ifs <;> omega
  · have h' := h (s.1, s.2 + (k : ZMod N₂))
    rw [hW] at h'
    convert h' using 1
    · ext v
      have := (v.2 - s.2).val_lt
      simp only [levels, Finset.mem_filter, mem_torusArcRectangle, Nat.lt_one_iff, ZMod.val_eq_zero,
        sub_eq_zero, ← val_eq_iff hk]
      omega
    · ext e
      obtain ⟨⟨v, w⟩, hlt, hadj⟩ := e
      have hc : v.2 ≠ w.2 → v.1 = w.1 := fun hne => hadj.elim (fun h => (hne h.1).elim) fun h => h.1
      have hne : ∀ {x y : ZMod N₂}, x + 1 = y → x ≠ y := fun h h' => by
        simp [h'] at h
      simp only [levelSeam, verticalWindowSeam, hW, Set.mem_ofPred_eq, val_eq_iff hk,
        ← add_one_eq_iff hk]
      constructor
      · rintro ⟨⟨hv, hw⟩, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
        · exact ⟨v, w, Or.inl ⟨rfl, rfl⟩, hv, hw, h₁, h₂, hc (h₁ ▸ hne h₂)⟩
        · exact ⟨w, v, Or.inr ⟨rfl, rfl⟩, hw, hv, h₁, h₂, (hc (h₁ ▸ (hne h₂).symm)).symm⟩
      · rintro ⟨v', w', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hv, hw, h₁, h₂, -⟩
        · exact ⟨⟨hv, hw⟩, Or.inl ⟨h₁, h₂⟩⟩
        · exact ⟨⟨hw, hv⟩, Or.inr ⟨h₁, h₂⟩⟩

/-- The bonds across the period are internal bonds of the rectangle. -/
theorem horizontalWindowSeam_subset (s : TorusVertex N₁ N₂) (a b : ℕ) :
    horizontalWindowSeam s a b ⊆
      regionInternalBonds (torusGraph N₁ N₂) (torusArcRectangle s a b) := by
  rintro e ⟨v, w, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩, hv, hw, -⟩
  exacts [⟨h₁ ▸ hv, h₂ ▸ hw⟩, ⟨h₁ ▸ hw, h₂ ▸ hv⟩]

/-- The bonds across the period are internal bonds of the rectangle. -/
theorem verticalWindowSeam_subset (s : TorusVertex N₁ N₂) (a b : ℕ) :
    verticalWindowSeam s a b ⊆
      regionInternalBonds (torusGraph N₁ N₂) (torusArcRectangle s a b) := by
  rintro e ⟨v, w, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩, hv, hw, -⟩
  exacts [⟨h₁ ▸ hv, h₂ ▸ hw⟩, ⟨h₁ ▸ hw, h₂ ▸ hv⟩]

/-- **Common ground states of the interactions with open ends.** A vector satisfies the
conditions of all cyclic \((H+1)\times K\) and \(H\times(K+1)\) rectangles with open ends if and
only if it is a multiple of the PEPS. -/
theorem IsNormalTorusArcWindowPEPS.forall_openedCondition_iff
    (hA : IsNormalTorusArcWindowPEPS H K A) (hH : 0 < H) (hK : 0 < K) (hN₁ : H + 1 ≤ N₁)
    (hN₂ : K + 1 ≤ N₂) (h3 : 3 ≤ N₁) (h3' : 3 ≤ N₂) :
    ((∀ s, SatisfiesOpenedRegionCondition A (torusArcRectangle s (H + 1) K)
        (torusArcRectangle s 1 K) (horizontalWindowSeam s (H + 1) K) ψ) ∧
      ∀ s, SatisfiesOpenedRegionCondition A (torusArcRectangle s H (K + 1))
        (torusArcRectangle s H 1) (verticalWindowSeam s H (K + 1)) ψ) ↔
      ψ ∈ Submodule.span ℂ {stateCoeff A} := by
  have hspan := (hA.regionParentGroundSpace_eq_span hH hK hN₁ hN₂
    (Sum.elim (fun s => torusArcRectangle s (H + 1) K) fun s => torusArcRectangle s H (K + 1))
    (fun s => ⟨Sum.inl s, rfl⟩) fun s => ⟨Sum.inr s, rfl⟩).1
  rw [← hspan, mem_regionParentGroundSpace_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ (s | s)
    · exact hA.satisfiesRegionCondition_of_horizontal_opened hH hK hN₁ h3 le_rfl (by omega) h₁ s
    · exact hA.satisfiesRegionCondition_of_vertical_opened hH hK hN₂ h3' le_rfl (by omega) h₂ s
  · intro h
    exact ⟨fun s => SatisfiesRegionCondition.opened (h (Sum.inl s)) hA.bondDim_pos _
        (horizontalWindowSeam_subset _ _ _),
      fun s => SatisfiesRegionCondition.opened (h (Sum.inr s)) hA.bondDim_pos _
        (verticalWindowSeam_subset _ _ _)⟩

/-- **Unique ground state of the parent Hamiltonian of a normal PEPS on the torus.** Let every
cyclic \(H\times K\) rectangle be injective, with \(N_1\ge\max(H+1,3)\) and \(N_2\ge\max(K+1,3)\).
Let the Hamiltonian be a sum over all cyclic \((H+1)\times K\) and \(H\times(K+1)\) rectangles of
positive interactions whose kernels are the ground spaces of these rectangles with open ends. Then
its kernel is spanned by the PEPS, which is nonzero.

Period two, possible only for \(H=1\) or \(K=1\), is not covered: there the square lattice has two
bonds between neighbouring columns or rows, and the torus graph has one. This convention is recorded
in `docs/paper-gaps/cpgsv21_normal_range_reduction.tex`.

Source: CPGSV21, arXiv:2011.12127, Theorem `thm:4:unique-gs-L0_plus_1`, second part, lines
2087--2095. -/
theorem IsNormalTorusArcWindowPEPS.ker_openedHamiltonian_eq_span
    (hA : IsNormalTorusArcWindowPEPS H K A) (hH : 0 < H) (hK : 0 < K) (hN₁ : H + 1 ≤ N₁)
    (hN₂ : K + 1 ≤ N₂) (h3 : 3 ≤ N₁) (h3' : 3 ≤ N₂)
    (h : (i : TorusVertex N₁ N₂ ⊕ TorusVertex N₁ N₂) →
      Matrix (RegionPhysicalConfig (d := d) (torusParentWindow H K i))
        (RegionPhysicalConfig (d := d) (torusParentWindow H K i)) ℂ)
    (hh : ∀ i, (h i).PosSemidef)
    (hker₁ : ∀ s, (Matrix.mulVecLin (h (Sum.inl s))).ker = openedRegionGroundSpace A
      (torusArcRectangle s (H + 1) K) (torusArcRectangle s 1 K) (horizontalWindowSeam s (H + 1) K))
    (hker₂ : ∀ s, (Matrix.mulVecLin (h (Sum.inr s))).ker = openedRegionGroundSpace A
      (torusArcRectangle s H (K + 1)) (torusArcRectangle s H 1) (verticalWindowSeam s H (K + 1))) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
      (torusParentWindow H K) h).hamiltonian).ker = Submodule.span ℂ {stateCoeff A} ∧
        stateCoeff A ≠ 0 := by
  refine ⟨?_, (hA.regionParentGroundSpace_eq_span hH hK hN₁ hN₂ (torusParentWindow H K)
    (fun s => ⟨Sum.inl s, rfl⟩) fun s => ⟨Sum.inr s, rfl⟩).2⟩
  ext ψ
  rw [mem_ker_hamiltonian_ofPlace_iff _ hh, Sum.forall,
    ← hA.forall_openedCondition_iff hH hK hN₁ hN₂ h3 h3']
  refine and_congr (forall_congr' fun s => forall_congr' fun τ => ?_)
    (forall_congr' fun s => forall_congr' fun τ => ?_)
  · rw [hker₁]; rfl
  · rw [hker₂]; rfl

end TNLean.PEPS
