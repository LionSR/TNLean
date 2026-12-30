/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryLocality
public import TNLean.PEPS.ParentHamiltonian.Gap.StripGap

/-!
# From per-site interactions on a perimeter to a PEPS gap

Place the virtual boundary bonds of the common patch in distinct slots on
a circle. Unused slots allow missing exterior bonds. Suppose the two
attachments are intervals with two long intervening arcs. For an interaction
of range `r`, group sites into layers of width `r` from each end of a cut.
A layer contains at most `4r` sites even if the attachments are very long.
This gives a uniform one-boundary estimate in terms of the interaction
strength per site and a bulk gap at a single width.
-/

@[expose] public section

open NormedSpace ManyBody Finset
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Overlap.Boundary

variable {I : Type*}

/-- The usual cyclic distance between `x` and `y` in `n` slots is at most `r`. -/
def Within (n x y r : ℕ) : Prop :=
  (x ≤ y + r ∧ y ≤ x + r) ∨ n + x ≤ y + r ∨ n + y ≤ x + r

/-- Distinct slots carrying the virtual bonds. The two attachment intervals
are `[a,b)` and `[c,d)`. Both intervening arcs have at least `w` slots. -/
structure Perimeter (L R : Finset I) (w : ℕ) where
  /-- Number of slots around the perimeter. -/
  size : ℕ
  /-- Slot of a boundary bond. -/
  pos : I → ℕ
  /-- A slot holds at most one bond. -/
  inj : Function.Injective pos
  /-- Every bond is on the perimeter. -/
  valid : ∀ x, pos x < size
  /-- Start of the left attachment. -/
  a : ℕ
  /-- End of the left attachment. -/
  b : ℕ
  /-- Start of the right attachment. -/
  c : ℕ
  /-- End of the right attachment. -/
  d : ℕ
  /-- First interval. -/
  ab : a ≤ b
  /-- First intervening arc. -/
  bc : b + w ≤ c
  /-- Second interval. -/
  cd : c ≤ d
  /-- End of the second attachment lies on the perimeter. -/
  bound : d ≤ size
  /-- Second intervening arc, wrapping around the origin. -/
  da : d + w ≤ size + a
  /-- The left attachment is an interval of slots. -/
  left : ∀ x, x ∈ L ↔ a ≤ pos x ∧ pos x < b
  /-- The right attachment is an interval of slots. -/
  right : ∀ x, x ∈ R ↔ c ≤ pos x ∧ pos x < d

namespace Perimeter

/-- The slots immediately before and after the seam at `a` have distance zero. -/
def seam (n a x : ℕ) : ℕ :=
  if x < a then min (a - 1 - x) (x + n - a) else min (x - a) (a + n - 1 - x)

/-- Radius in sites around the two seams of one attachment. -/
def radius (n a b x : ℕ) : ℕ := min (seam n a x) (seam n b x)

private lemma seam_step {n a x y r : ℕ} (ha : a ≤ n) (hx : x < n) (hy : y < n)
    (h : Within n x y r) : seam n a x ≤ seam n a y + r := by
  unfold Within at h
  unfold seam
  split_ifs <;> omega

private lemma radius_step {n a b x y r : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (hx : x < n) (hy : y < n) (h : Within n x y r) :
    radius n a b x ≤ radius n a b y + r := by
  have ha' := seam_step (hab.trans hb) hx hy h
  have hb' := seam_step hb hx hy h
  unfold radius
  omega

private lemma cross {n a b x y r : ℕ} (hab : a ≤ b) (hb : b ≤ n) (hx : x < n)
    (hy : y < n) (h : Within n x y r) (hxy : ¬ ((a ≤ x ∧ x < b) ↔ (a ≤ y ∧ y < b))) :
    radius n a b x < r := by
  unfold Within at h
  unfold radius seam
  split_ifs <;> omega

private lemma seam_sep {n a b x k : ℕ} (hx : x < n) (hb : b ≤ n)
    (hab : a + 2 * k ≤ b) (hba : b + 2 * k ≤ n + a)
    (ha : seam n a x < k) (hb' : seam n b x < k) : False := by
  unfold seam at ha hb'
  split_ifs at ha hb' <;> omega

private def slots (n a j : ℕ) : Finset ℕ :=
  {if a + j < n then a + j else a + j - n,
   if j < a then a - 1 - j else a + n - 1 - j}

private lemma mem_slots {n a x j : ℕ} (ha : a ≤ n) (hx : x < n) (h : seam n a x = j) :
    x ∈ slots n a j := by
  simp only [slots, mem_insert, mem_singleton]
  unfold seam at h
  split_ifs at * <;> omega

private lemma slots_card (n a j : ℕ) : (slots n a j).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

variable {L R : Finset I} {w : ℕ} (p : Perimeter L R w)

private lemma card_radius [Fintype I] {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.size)
    (j : ℕ) : (univ.filter fun x ↦ radius p.size a b (p.pos x) = j).card ≤ 4 := by
  rw [← card_image_of_injective _ p.inj]
  refine (card_le_card (t := slots p.size a j ∪ slots p.size b j) ?_).trans
    ((card_union_le _ _).trans (add_le_add (slots_card _ _ _) (slots_card _ _ _)))
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  have h := (mem_filter.mp hy).2
  unfold radius at h
  rw [mem_union]
  rcases le_total (seam p.size a (p.pos y)) (seam p.size b (p.pos y)) with h' | h'
  · exact .inl (mem_slots (hab.trans hb) (p.valid _) ((min_eq_left h').symm.trans h))
  · exact .inr (mem_slots hb (p.valid _) ((min_eq_right h').symm.trans h))

/-- One level is a band of `r` consecutive radii. -/
def level (a b r : ℕ) (x : I) : ℕ := radius p.size a b (p.pos x) / r

theorem card_level [Fintype I] {a b r : ℕ}
    (hab : a ≤ b) (hb : b ≤ p.size) (hr : 0 < r) (j : ℕ) :
    (univ.filter fun x ↦ p.level a b r x = j).card ≤ 4 * r := by
  classical
  let F := fun k ↦ univ.filter fun x ↦ radius p.size a b (p.pos x) = k
  refine (card_le_card (t := (Ico (j * r) ((j + 1) * r)).biUnion F) ?_).trans
    (card_biUnion_le.trans ?_)
  · intro x hx
    have h : radius p.size a b (p.pos x) / r = j := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨_, mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hr).mp h.ge,
      (Nat.div_lt_iff_lt_mul hr).mp (by omega)⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  · refine (Finset.sum_le_sum fun k _ ↦ p.card_radius hab hb k).trans ?_
    simp [Nat.card_Ico, add_mul, Nat.mul_comm]

variable {ι : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [Fintype ι] {S : ι → Finset I}

/-- Interactions of range `r` and incident norm at most `J` per slot.
Empty supports add a scalar and do not affect the estimates. -/
structure Local (Φ : Interaction X S) (r : ℕ) (J : ℝ) : Prop where
  /-- Diameter measured around the circle. -/
  range : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, Within p.size (p.pos x) (p.pos y) r
  /-- The sum counts any term touching the site just once. -/
  strength : ∀ x, ∑ i with x ∈ S i, ‖Φ.term i‖ ≤ J

/-- Strength per level after blocking into bands of width `r`. -/
noncomputable def budget (r : ℕ) (J : ℝ) : ℝ := 4 * r * J

variable {p} {Φ : Interaction X S} {r N : ℕ} {J : ℝ}

private lemma strength_of_card (s : Local p Φ r J) (hJ : 0 ≤ J)
    (δ : I → ℕ) (j : ℕ) (hc : (univ.filter fun x ↦ δ x = j).card ≤ 4 * r) :
    ∑ i with ∃ x ∈ S i, δ x = j, ‖Φ.term i‖ ≤ budget r J := by
  classical
  let T := univ.filter fun x ↦ δ x = j
  have h : ∑ i with ∃ x ∈ S i, δ x = j, ‖Φ.term i‖ ≤
      ∑ x ∈ T, ∑ i with x ∈ S i, ‖Φ.term i‖ := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun i _ ↦ ?_
    split
    · rename_i hi
      obtain ⟨x, hx, hδ⟩ := hi
      exact (ite_eq_left hx : (if x ∈ S i then ‖Φ.term i‖ else 0) = _).ge.trans
        (single_le_sum (f := fun y ↦ if y ∈ S i then ‖Φ.term i‖ else 0)
          (fun y _ ↦ by split <;> simp) (show x ∈ T from mem_filter.mpr ⟨mem_univ _, hδ⟩))
    · exact sum_nonneg fun _ _ ↦ by split <;> simp
  refine h.trans ((sum_le_sum fun x _ ↦ s.strength x).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hJ

private lemma radius_zero {a b : ℕ} (s : Local p Φ r J) (hab : a ≤ b)
    (hb : b ≤ p.size) (U : Finset I) (hu : ∀ x, x ∈ U ↔ a ≤ p.pos x ∧ p.pos x < b)
    (i : ι) (hc : ¬ S i ⊆ Uᶜ) (hd : ¬ S i ⊆ U) (x : I) (hx : x ∈ S i) :
    p.level a b r x = 0 := by
  obtain ⟨y, hy, hny⟩ := not_subset.mp hc
  obtain ⟨z, hz, hnz⟩ := not_subset.mp hd
  rw [mem_compl, not_not] at hny
  apply Nat.div_eq_of_lt
  by_cases hx' : x ∈ U
  · exact cross hab hb (p.valid x) (p.valid z) (s.range _ _ hx _ hz)
      (by rw [← hu x, ← hu z]; tauto)
  · exact cross hab hb (p.valid x) (p.valid y) (s.range _ _ hx _ hy)
      (by rw [← hu x, ← hu y]; tauto)

private lemma level_range {a b : ℕ} (s : Local p Φ r J)
    (hab : a ≤ b) (hb : b ≤ p.size) (hr : 0 < r)
    (i : ι) (x : I) (hx : x ∈ S i) (y : I) (hy : y ∈ S i) :
    p.level a b r x ≤ p.level a b r y + 1 := by
  have h := Nat.div_le_div_right (c := r)
    (radius_step hab hb (p.valid x) (p.valid y) (s.range _ _ hx _ hy))
  rwa [Nat.add_div_right _ hr] at h

omit [DecidableEq I] in
private lemma radius_lt {a b : ℕ} (hr : 0 < r) {x : I}
    (hx : x ∈ zone (p.level a b r) (N * 1)) :
    radius p.size a b (p.pos x) < (N + 1) * r := by
  apply (Nat.div_lt_iff_lt_mul hr).mp
  exact Nat.lt_succ_of_le (by simpa only [mul_one, level] using (mem_filter.mp hx).2)

omit [DecidableEq I] in
private lemma away_left (hr : 0 < r) (hw : 2 * ((N + 1) * r) ≤ w) :
    Disjoint (zone (p.level p.a p.b r) (N * 1)) R := by
  rw [disjoint_left]
  intro x hx hy
  have h := radius_lt hr hx
  have ha := p.ab
  have hb := p.bc
  have hd := p.da
  have h' := (p.right x).mp hy
  unfold radius seam at h
  split_ifs at h <;> omega

omit [DecidableEq I] in
private lemma away_right (hr : 0 < r) (hw : 2 * ((N + 1) * r) ≤ w) :
    Disjoint (zone (p.level p.c p.d r) (N * 1)) L := by
  rw [disjoint_left]
  intro x hx hy
  have h := radius_lt hr hx
  have hb := p.bc
  have hc := p.cd
  have hd := p.da
  have h' := (p.left x).mp hy
  unfold radius seam at h
  split_ifs at h <;> omega

omit [DecidableEq I] in
private lemma separated (hr : 0 < r) (hw : 2 * ((N + 1) * r) ≤ w) :
    Disjoint (zone (p.level p.a p.b r) (N * 1)) (zone (p.level p.c p.d r) (N * 1)) := by
  rw [disjoint_left]
  intro x hx hy
  have h₁ := radius_lt hr hx
  have h₂ := radius_lt hr hy
  have ha := p.ab
  have hb := p.bc
  have hc := p.cd
  have hd := p.da
  have hf := p.bound
  unfold radius at h₁ h₂
  rcases min_lt_iff.mp h₁ with h | h <;> rcases min_lt_iff.mp h₂ with g | g <;>
    exact seam_sep (p.valid _) (by omega) (by omega) (by omega) h g

/-- A perimeter with two buffers of length at least `2(N+1)r` has
nonintersecting neighborhoods of depth `N` in bands of width `r`. -/
theorem Local.levels (s : Local p Φ r J) (hJ : 0 ≤ J) (hr : 0 < r)
    (hw : 2 * ((N + 1) * r) ≤ w) :
    Levels Φ L R (p.level p.a p.b r) 1 N (budget r J) ∧
      Levels Φ R L (p.level p.c p.d r) 1 N (budget r J) ∧
      Disjoint (zone (p.level p.a p.b r) (N * 1)) (zone (p.level p.c p.d r) (N * 1)) := by
  have hb' : p.b ≤ p.size :=
    (Nat.le_add_right _ w).trans (p.bc.trans (p.cd.trans p.bound))
  exact ⟨⟨level_range s p.ab hb' hr,
      fun j ↦ strength_of_card s hJ _ _ (p.card_level p.ab hb' hr j),
      radius_zero s p.ab hb' L p.left, away_left hr hw⟩,
    ⟨level_range s p.cd p.bound hr,
      fun j ↦ strength_of_card s hJ _ _ (p.card_level p.cd p.bound hr j),
      radius_zero s p.cd p.bound R p.right, away_right hr hw⟩,
    separated hr hw⟩

end Perimeter

end TNLean.PEPS.Overlap.Boundary

namespace TNLean.PEPS.Overlap

open Boundary Matrix

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {d : ℕ} {w r N : ℕ} {J θ : ℝ} (A : Tensor Γ d)

namespace Triplet

/-- Locality of the logarithm of the Gram matrix for this middle region
alone. The sites of the interaction are the actual virtual bonds. A finite
set of terms is indexed by `Fin m`, with `m` allowed to depend on the region. -/
def LocalPerimeter (g : Triplet V) (w r : ℕ) (J : ℝ) : Prop :=
  (∀ e : RegionBoundaryEdge Γ g.Y, 0 < A.bondDim e.val) ∧
  ∃ (m : ℕ) (S : Fin m → Finset (RegionBoundaryEdge Γ g.Y)) (Φ : Interaction (g.site A) S)
    (p : Perimeter (g.boundary A).left (g.boundary A).right w),
    p.Local Φ r J ∧ Φ.hamiltonian.IsHermitian ∧
    (openRegionCoefficientMatrix A g.Y)ᴴ * openRegionCoefficientMatrix A g.Y =
      exp Φ.hamiltonian * exp Φ.hamiltonian

/-- Turn ordinary per-site interaction bounds into a one-boundary test. -/
theorem factorization_of_perimeter {g : Triplet V} (hl : g.LocalPerimeter A w r J)
    (hr : 0 < r) (hJ : 0 ≤ J) (hN : 0 < N) (hw : 2 * ((N + 1) * r) ≤ w)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    g.HasFactorization A (localityConstant 1 (Perimeter.budget r J) θ * θ ^ N) := by
  obtain ⟨hA, m, S, Φ, p, s, hd, hg⟩ := hl
  obtain ⟨h₁, h₂, hs⟩ := s.levels hJ hr hw
  exact g.factorization_of_local_boundary A Φ hA hd hg h₁ h₂ hs one_pos hN hθ hθ1

end Triplet

namespace StripCover

variable {D : Finset V} {n : ℕ} (c : StripCover Γ D n)

/-- Only the common layers of neighboring strips require estimates. -/
def LocalPerimeters (w r : ℕ) (J : ℝ) : Prop :=
  ∀ k, k < n → (Triplet.ofPair (c.strip k) (c.strip (k + 1))).LocalPerimeter A w r J

/-- The perimeter length and the number of tested layers do not enter the error. -/
theorem factorizations_of_perimeters (hl : c.LocalPerimeters A w r J)
    (hr : 0 < r) (hJ : 0 ≤ J) (hN : 0 < N) (hw : 2 * ((N + 1) * r) ≤ w)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    c.HasFactorizations A (localityConstant 1 (Perimeter.budget r J) θ * θ ^ N) :=
  fun k hk ↦ Triplet.factorization_of_perimeter A (hl k hk) hr hJ hN hw hθ hθ1

end StripCover

namespace Square

/-- **One width works for every square-lattice box.** Fix the interaction
range, the strength per site and a target error. Uniform locality on each
tested boundary at the chosen width suffices, without translation invariance
or matching Hamiltonians on different rectangles. -/
theorem exists_width (hr : 0 < r) (hJ : 0 ≤ J)
    {ε : ℝ} (hε : 0 < ε) (hε2 : 2 * ε < 1) :
    ∃ w : ℕ, ∃ hw : 0 < w, ∀ (a b d : ℕ) (Ψ : Tensor (squareLatticeGraph a b) d),
      stateCoeff Ψ ≠ 0 →
      (vertical a b w hw).LocalPerimeters Ψ w r J →
      (∀ i, (horizontal a b w hw i).LocalPerimeters Ψ w r J) →
      let D := patches a b w hw
      let H := (Interaction.ofPlace (X := fun _ ↦ Fin d) D
        (fun i ↦ canonicalRegionParentInteraction Ψ (D i))).hamiltonian
      H.mulVecLin.ker = Submodule.span ℂ {stateCoeff Ψ} ∧ IsGapped H 0 ((1 - 2 * ε) ^ 2) := by
  let C := localityConstant 1 (Perimeter.budget r J) (1 / 2)
  have hC : 0 ≤ C := by
    unfold C localityConstant cutNorm cutError Perimeter.budget
    positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < C + 1))
    (by norm_num : (1 : ℝ) / 2 < 1)
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos _
  let w := 2 * ((N + 1) * r)
  have hw : 0 < w := by unfold w; positivity
  have h₀ : 0 ≤ C * (1 / 2) ^ N := by positivity
  have h₁ : C * (1 / 2) ^ N ≤ ε := by
    rw [show N = n + 1 from rfl, pow_succ]
    have h := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hn
    nlinarith [show 0 < (1 / 2 : ℝ) ^ n by positivity]
  have h₂ : 2 * (C * (1 / 2) ^ N) < 1 := by linarith
  refine ⟨w, hw, fun a b d Ψ hΨ hv hh ↦ ?_⟩
  obtain ⟨hk, hg⟩ := gap a b w hw Ψ hΨ h₀ h₂
    ((vertical a b w hw).factorizations_of_perimeters Ψ hv hr hJ hN le_rfl
      (by norm_num) (by norm_num))
    (fun i ↦ (horizontal a b w hw i).factorizations_of_perimeters Ψ (hh i)
      hr hJ hN le_rfl (by norm_num) (by norm_num))
  exact ⟨hk, hg.mono (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩

end Square

end TNLean.PEPS.Overlap
