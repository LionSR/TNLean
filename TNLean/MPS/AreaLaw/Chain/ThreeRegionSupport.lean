/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.ThreeRegion.Cut
public import QICLean.ManyBody.Sites.Lattice.Chain
public import QICLean.ManyBody.Sites.Placement.Basic
public import TNLean.MPS.AreaLaw.Chain.TwoCutEdgeSupports

/-!
# Support of three-region operator factors

An operator supported on a set of sites induces the corresponding support
on its partial matrix elements in the middle region. Canonical embeddings
and equality of middle factors are expressed in the same three-region
coordinates `ManyBody.threeCutEquiv` of regions `A ⊆ B`, whose middle region
is `B \ A`; for two disjoint regions `T` and `E` these are the coordinates of
`A = T` and `B = T ∪ E`, whose middle region `(T ∪ E) \ T` is `E`.

For two windows of nearest-neighbour operators, the regional factors may
be chosen with their original labels. The selected crossings have operator
Schmidt rank at most the square of the local dimension. The other window
terms have middle factors supported on the complement of the strict core.
Their weighted sum is the central term plus an operator with that support.

The conclusions include zero local dimension and empty regions wherever
the stated data exist. No commutativity of the operators is assumed.

## References

Supporting locality algebra for ALVV, arXiv:1602.08828v2,
equation H-mid-cut, lines 810–821, and Proposition 5.7, lines 1324–1333.
-/

@[expose] public section

open ManyBody (disjoint_interval_interval interval interval_mono mem_interval)

open Matrix
open scoped BigOperators Kronecker

noncomputable section

namespace TNLean.MPS.AreaLaw

/-- Every matrix on a subsingleton configuration type has any designated
support. This supplies the zero-local-dimension branches without adding a
nonempty-site or nonempty-configuration premise. -/
private theorem isSupportedOn_of_subsingleton_siteConfig
    {V : Type*} {n : V → ℕ}
    [Subsingleton (∀ v, Fin (n v))]
    (X : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) (D : Finset V) :
    ManyBody.IsSupportedOn X D := by
  refine ⟨?_, ?_⟩
  · intro σ τ hστ
    obtain ⟨v, _hv, hne⟩ := hστ
    exact False.elim (hne (congrFun (Subsingleton.elim σ τ) v))
  · intro σ τ σ' τ' _h1 _h2 _h3 _h4
    exact congrArg₂ X (Subsingleton.elim σ σ') (Subsingleton.elim τ τ')

/-- In three-region coordinates, a configuration glued from `((x, y), z)` and one glued from
`((x, y'), z)` agree at every site of `D` when `y` and `y'` agree at the sites of `D` in the
middle region `B \ A`. -/
private theorem threeCutEquiv_symm_agree_of_middle
    {V : Type*} [DecidableEq V] {q : ℕ} {A B : Finset V} (hAB : A ⊆ B) (D : Finset V)
    (c : A → Fin q) (x x' : ↥(B \ A) → Fin q) (r : {v // v ∉ B} → Fin q)
    (hxx' : ∀ e ∈ Finset.univ.filter (fun e : ↥(B \ A) ↦ e.val ∈ D), x e = x' e) :
    ∀ v ∈ D, (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm ((c, x), r) v =
      (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm ((c, x'), r) v := by
  intro v hvD
  by_cases hvM : v ∈ B \ A
  · rw [ManyBody.threeCutEquiv_symm_apply_of_mem_sdiff hAB hvM,
      ManyBody.threeCutEquiv_symm_apply_of_mem_sdiff hAB hvM]
    exact hxx' ⟨v, hvM⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD⟩)
  · by_cases hvA : v ∈ A
    · rw [ManyBody.threeCutEquiv_symm_apply_of_mem hAB hvA,
        ManyBody.threeCutEquiv_symm_apply_of_mem hAB hvA]
    · have hvB : v ∉ B := fun hvB ↦ hvM (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩)
      rw [ManyBody.threeCutEquiv_symm_apply_of_not_mem hAB hvB,
        ManyBody.threeCutEquiv_symm_apply_of_not_mem hAB hvB]

/-- In three-region coordinates, at a site of `D` the configurations glued from
`((a, x), z)` and `((b, y), w)` agree if and only if those glued from `((a, x'), z)` and
`((b, y'), w)` agree, when `x, y` and `x', y'` agree at the middle sites outside `D`. -/
private theorem threeCutEquiv_symm_coincide_iff
    {V : Type*} [DecidableEq V] {q : ℕ} {A B : Finset V} (hAB : A ⊆ B) (D : Finset V)
    (a b : A → Fin q) (x y x' y' : ↥(B \ A) → Fin q) (z w : {v // v ∉ B} → Fin q)
    (h3 : ∀ e ∉ Finset.univ.filter (fun e : ↥(B \ A) ↦ e.val ∈ D), x e = y e)
    (h4 : ∀ e ∉ Finset.univ.filter (fun e : ↥(B \ A) ↦ e.val ∈ D), x' e = y' e) :
    ∀ v ∉ D, ((ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm ((a, x), z) v =
        (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm ((b, y), w) v ↔
      (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm ((a, x'), z) v =
        (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm ((b, y'), w) v) := by
  intro v hvD
  by_cases hvM : v ∈ B \ A
  · rw [ManyBody.threeCutEquiv_symm_apply_of_mem_sdiff hAB hvM,
      ManyBody.threeCutEquiv_symm_apply_of_mem_sdiff hAB hvM,
      ManyBody.threeCutEquiv_symm_apply_of_mem_sdiff hAB hvM,
      ManyBody.threeCutEquiv_symm_apply_of_mem_sdiff hAB hvM]
    have heD : (⟨v, hvM⟩ : ↥(B \ A)) ∉
        Finset.univ.filter (fun e : ↥(B \ A) ↦ e.val ∈ D) := by
      intro he
      exact hvD (Finset.mem_filter.mp he).2
    exact ⟨fun _ ↦ h4 _ heD, fun _ ↦ h3 _ heD⟩
  · by_cases hvA : v ∈ A
    · rw [ManyBody.threeCutEquiv_symm_apply_of_mem hAB hvA,
        ManyBody.threeCutEquiv_symm_apply_of_mem hAB hvA,
        ManyBody.threeCutEquiv_symm_apply_of_mem hAB hvA,
        ManyBody.threeCutEquiv_symm_apply_of_mem hAB hvA]
    · have hvB : v ∉ B := fun hvB ↦ hvM (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩)
      rw [ManyBody.threeCutEquiv_symm_apply_of_not_mem hAB hvB,
        ManyBody.threeCutEquiv_symm_apply_of_not_mem hAB hvB,
        ManyBody.threeCutEquiv_symm_apply_of_not_mem hAB hvB,
        ManyBody.threeCutEquiv_symm_apply_of_not_mem hAB hvB]

/-- The right operator blocks of the actual left crossing inherit the
original operator's support in the middle region `B \ A` of the three-region
coordinates of `A ⊆ B`. The outer bra and ket need not agree outside the
original support. Supporting locality algebra for ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333. -/
theorem operatorBlock_isSupportedOn_of_threeCut_left
    {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {A B : Finset V} (hAB : A ⊆ B) (D : Finset V)
    (P : Matrix (V → Fin q) (V → Fin q) ℂ)
    (hP : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) P D)
    (UL : Matrix ((A → Fin q) × (↥(B \ A) → Fin q))
      ((A → Fin q) × (↥(B \ A) → Fin q)) ℂ)
    (hUL : P.submatrix (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm
        (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm =
      UL ⊗ₖ (1 : Matrix ({v // v ∉ B} → Fin q) ({v // v ∉ B} → Fin q) ℂ))
    (a b : A → Fin q) :
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (Matrix.operatorBlock UL a b)
      (Finset.univ.filter (fun e : ↥(B \ A) ↦ e.val ∈ D)) := by
  classical
  by_cases hq : q = 0
  · subst q
    exact isSupportedOn_of_subsingleton_siteConfig (n := fun _ : ↥(B \ A) ↦ 0)
      (Matrix.operatorBlock UL a b)
      (Finset.univ.filter (fun e : ↥(B \ A) ↦ e.val ∈ D))
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    let g := ManyBody.threeCutEquiv (fun _ : V ↦ Fin q) hAB
    let r₀ : {v // v ∉ B} → Fin q := fun _ ↦ ⟨0, hqpos⟩
    have hslice (x y : ↥(B \ A) → Fin q) :
        Matrix.operatorBlock UL a b x y = P (g.symm ((a, x), r₀))
          (g.symm ((b, y), r₀)) := by
      have h := congrFun (congrFun hUL ((a, x), r₀)) ((b, y), r₀)
      change P (g.symm ((a, x), r₀)) (g.symm ((b, y), r₀)) =
        UL (a, x) (b, y) *
          (1 : Matrix ({v // v ∉ B} → Fin q) ({v // v ∉ B} → Fin q) ℂ) r₀ r₀ at h
      simpa only [Matrix.operatorBlock, Matrix.one_apply_eq, mul_one] using h.symm
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨e, heD, hne⟩ := hxy
      have heD' : e.val ∉ D := by
        intro he
        exact heD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      rw [hslice x y]
      apply hP.1
      refine ⟨e.val, heD', ?_⟩
      rw [ManyBody.threeCutEquiv_symm_apply_of_mem_sdiff hAB e.property,
        ManyBody.threeCutEquiv_symm_apply_of_mem_sdiff hAB e.property]
      exact hne
    · intro x y x' y' h1 h2 h3 h4
      rw [hslice x y, hslice x' y']
      exact hP.apply_eq (threeCutEquiv_symm_agree_of_middle hAB D a x x' r₀ h1)
        (threeCutEquiv_symm_agree_of_middle hAB D b y y' r₀ h2)
        (threeCutEquiv_symm_coincide_iff hAB D a b x y x' y' r₀ r₀ h3 h4)

/-- An actual ordinary middle factor inherits the original support restricted
to the middle-site subtype `B \ A`, including zero local dimension and empty
regions. Supporting locality algebra for ALVV, arXiv:1602.08828v2,
equation H-mid-cut, lines 810–821, and Proposition 5.7, lines 1324–1333. -/
private theorem isSupportedOn_of_threeCut_middle
    {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {A B : Finset V} (hAB : A ⊆ B) (D : Finset V)
    (P : Matrix (V → Fin q) (V → Fin q) ℂ)
    (hP : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) P D)
    (W : Matrix (↥(B \ A) → Fin q) (↥(B \ A) → Fin q) ℂ)
    (hW : P.submatrix (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm
        (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm =
      ((1 : Matrix (A → Fin q) (A → Fin q) ℂ) ⊗ₖ W) ⊗ₖ
        (1 : Matrix ({v // v ∉ B} → Fin q) ({v // v ∉ B} → Fin q) ℂ)) :
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) W
      (Finset.univ.filter (fun e : ↥(B \ A) ↦ e.val ∈ D)) := by
  classical
  by_cases hq : q = 0
  · subst q
    exact isSupportedOn_of_subsingleton_siteConfig (n := fun _ : ↥(B \ A) ↦ 0) W _
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    let a : A → Fin q := fun _ ↦ ⟨0, hqpos⟩
    have hsupp := operatorBlock_isSupportedOn_of_threeCut_left
      hAB D P hP ((1 : Matrix (A → Fin q) (A → Fin q) ℂ) ⊗ₖ W)
      hW a a
    have hblock : Matrix.operatorBlock
        ((1 : Matrix (A → Fin q) (A → Fin q) ℂ) ⊗ₖ W) a a = W := by
      ext x y
      simp only [Matrix.operatorBlock, Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq, one_mul]
    simpa only [hblock] using hsupp

/-- An operator on the sites `[x, y)`, all on one side of each of the cuts after `u` and `v`, is a
regional operator for the regions `T = [0, u]`, `E = [u + 1, v]` and the rest of the chain, and
its middle factor acts on the sites of `[x, y)`. For an interval that meets a cut the three
operators are zero. Supporting ALVV, arXiv:1602.08828v2, `eq:H-mid-cut`, lines 810–821. -/
private theorem exists_regionalSum_of_interval {L q u v x y : ℕ}
    {X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hX : X ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (interval L x y : Finset (Fin L))) :
    let T := interval L 0 (u + 1)
    let E := interval L (u + 1) (v + 1)
    let g := ManyBody.threeCutEquiv (fun _ : Fin L ↦ Fin q) (Finset.subset_union_left : T ⊆ T ∪ E)
    ∃ B C D, (y ≤ u + 1 ∨ u + 1 ≤ x ∧ y ≤ v + 1 ∨ u ≤ v ∧ v + 1 ≤ x →
        X.submatrix g.symm g.symm = regionalSum T E B C D) ∧
      (C = 0 ∨ u + 1 ≤ x ∧ y ≤ v + 1) ∧ (B = 0 ∨ y ≤ u + 1) ∧ (D = 0 ∨ v + 1 ≤ x) ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) C
        (Finset.univ.filter fun e : ↥((T ∪ E) \ T) ↦ e.val ∈ interval L x y) := by
  intro T E g
  have hAB : T ⊆ T ∪ E := Finset.subset_union_left
  have hM : (T ∪ E) \ T = E :=
    Finset.union_sdiff_cancel_left (disjoint_interval_interval (L := L) 0 _ _)
  have h0 := zero_mem (ManyBody.supportedOperators (fun _ ↦ Fin q)
    (Finset.univ.filter fun e : ↥((T ∪ E) \ T) ↦ e.val ∈ interval L x y))
  by_cases h1 : y ≤ u + 1
  · obtain ⟨B, hB⟩ := ManyBody.exists_reindex_threeCutEquiv_eq_kronecker_one_kronecker_one hAB
      (interval_mono (Nat.zero_le x) h1) hX
    exact ⟨B, 0, 0, fun _ ↦ by simpa [regionalSum] using hB, .inl rfl, .inr h1, .inl rfl, h0⟩
  by_cases h2 : u + 1 ≤ x ∧ y ≤ v + 1
  · obtain ⟨C, hC⟩ := ManyBody.exists_reindex_threeCutEquiv_eq_one_kronecker_kronecker_one hAB
      ((interval_mono h2.1 h2.2).trans hM.ge) hX
    exact ⟨0, C, 0, fun _ ↦ by simpa [regionalSum] using hC, .inr h2, .inl rfl, .inl rfl,
      isSupportedOn_of_threeCut_middle hAB _ X hX C hC⟩
  by_cases h3 : u ≤ v ∧ v + 1 ≤ x
  · obtain ⟨D, hD⟩ := ManyBody.exists_reindex_threeCutEquiv_eq_one_kronecker hAB (fun i hi ↦ by
      simp only [Finset.mem_compl, Finset.mem_union, T, E, mem_interval] at hi ⊢; omega) hX
    exact ⟨0, 0, D, fun _ ↦ by simpa [regionalSum] using hD, .inl rfl, .inl rfl, .inr h3.2, h0⟩
  · exact ⟨0, 0, 0, fun h ↦ by tauto, .inl rfl, .inl rfl, .inl rfl, h0⟩

/-- Simultaneous regional forms for the two-window family of ALVV,
arXiv:1602.08828v2, `eq:H-mid-cut`, lines 810–821, in the three-region
coordinates of `T`, of the middle region `(T ∪ E) \ T` (which is `E`) and of the
complement of `T ∪ E`. The three bulk operators are independently supplied; no
equality with complementary bond sums is required.
The regional pieces are chosen by the original label and selected edge position.
The central label has only a middle component, while every window middle
component is supported outside the strict core interior. -/
theorem exists_threeCut_two_window_factors_with_collars
    {L q ℓ a b : ℕ}
    {F : TwoWindowLabel ℓ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hF : IsTwoWindowFamily a b F)
    (hab : a + 2 * ℓ ≤ b) (hb : b + 2 * ℓ ≤ L - 1)
    (p s : Fin (2 * ℓ)) :
    let T := interval L 0 ((a + p.val) + 1)
    let E := interval L ((a + p.val) + 1) ((b + s.val) + 1)
    let M := (T ∪ E) \ T
    let CL : Finset M := Finset.univ.filter
      (fun x : M ↦ x.val.val < a + 2 * ℓ + 1)
    let CR : Finset M := Finset.univ.filter
      (fun x : M ↦ b ≤ x.val.val)
    ∃ (HL : TwoWindowLabel ℓ → Matrix (T → Fin q) (T → Fin q) ℂ)
      (HM : TwoWindowLabel ℓ → Matrix (M → Fin q) (M → Fin q) ℂ)
      (HR : TwoWindowLabel ℓ →
        Matrix ({v // v ∉ T ∪ E} → Fin q) ({v // v ∉ T ∪ E} → Fin q) ℂ)
      (UL : Matrix ((T → Fin q) × (M → Fin q))
        ((T → Fin q) × (M → Fin q)) ℂ)
      (VR : Matrix ((M → Fin q) × ({v // v ∉ T ∪ E} → Fin q))
        ((M → Fin q) × ({v // v ∉ T ∪ E} → Fin q)) ℂ),
      IsThreeCutForm T E F (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inr s)) HL HM HR UL VR ∧
      HM (Sum.inr 0) = 0 ∧ HM (Sum.inr 2) = 0 ∧
      HL (Sum.inr 1) = 0 ∧ HR (Sum.inr 1) = 0 ∧
      (∀ r, r ≤ p → HM (Sum.inl (Sum.inl r)) = 0) ∧
      (∀ r, s ≤ r → HM (Sum.inl (Sum.inr r)) = 0) ∧
      (∀ r, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
        (HM (Sum.inl (Sum.inl r))) CL) ∧
      (∀ r, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
        (HM (Sum.inl (Sum.inr r))) CR) := by
  classical
  intro T E M CL CR
  have hp := p.isLt
  have hs := s.isLt
  obtain ⟨UL, VR, hform⟩ := exists_isThreeCutForm_of_crossing_bonds (u := a + p.val)
    (v := b + s.val) (by omega) (by omega) (hF.left p) (hF.right s)
  -- The interval on which each term acts.
  let lo : TwoWindowLabel ℓ → ℕ :=
    Sum.elim (Sum.elim (fun r ↦ a + r) (fun r ↦ b + r)) ![0, a + 2 * ℓ, b + 2 * ℓ]
  let hi : TwoWindowLabel ℓ → ℕ :=
    Sum.elim (Sum.elim (fun r ↦ a + r + 2) (fun r ↦ b + r + 2)) ![a + 1, b + 1, L]
  have hsupp : ∀ r, F r ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
      (interval L (lo r) (hi r) : Finset (Fin L)) := by
    rintro ((r | r) | j)
    · exact hF.left r
    · exact hF.right r
    · fin_cases j
      exacts [hF.leftBulk, hF.middleBulk, hF.rightBulk]
  choose HL HM HR hreg hC hB hD hCsupp using fun r ↦
    exists_regionalSum_of_interval (u := a + p.val) (v := b + s.val) (hsupp r)
  refine ⟨HL, HM, HR, UL, VR, hform HL HM HR fun r hru hrv ↦ hreg r ?_,
    (hC _).resolve_right ?_, (hC _).resolve_right ?_, (hB _).resolve_right ?_,
    (hD _).resolve_right ?_, fun r hr ↦ (hC _).resolve_right ?_, fun r hr ↦ (hC _).resolve_right ?_,
    fun r ↦ (hCsupp _).mono fun x hx ↦ ?_, fun r ↦ (hCsupp _).mono fun x hx ↦ ?_⟩
  · rcases r with (r | r) | j
    · have : r.val ≠ p.val := fun h ↦ hru (by rw [Fin.ext h])
      simp only [lo, hi, Sum.elim_inl]
      omega
    · have : r.val ≠ s.val := fun h ↦ hrv (by rw [Fin.ext h])
      simp only [lo, hi, Sum.elim_inl, Sum.elim_inr]
      omega
    · fin_cases j <;> simp [lo, hi]; omega
  any_goals
    have h := mem_interval.mp (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [lo, hi, Sum.elim_inl, Sum.elim_inr] at h
    omega
  all_goals simp [lo, hi]
  all_goals omega

/-- The left partial blocks of the actual right crossing inherit the original
support in the middle region `B \ A` of the three-region coordinates of
`A ⊆ B`. The two right configurations need not agree off the original
support. Supporting locality algebra for ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333. -/
theorem interval_isSupportedOn_of_threeCut_right
    {V : Type*} [DecidableEq V] {q : ℕ}
    {A B : Finset V} (hAB : A ⊆ B) (D : Finset V)
    (P : Matrix (V → Fin q) (V → Fin q) ℂ)
    (hP : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) P D)
    (VR : Matrix ((↥(B \ A) → Fin q) × ({v // v ∉ B} → Fin q))
      ((↥(B \ A) → Fin q) × ({v // v ∉ B} → Fin q)) ℂ)
    (hVR : P.submatrix (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm
        (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm =
      ((1 : Matrix (A → Fin q) (A → Fin q) ℂ) ⊗ₖ VR).reindex
        (Equiv.prodAssoc (A → Fin q) (↥(B \ A) → Fin q) ({v // v ∉ B} → Fin q)).symm
        (Equiv.prodAssoc (A → Fin q) (↥(B \ A) → Fin q) ({v // v ∉ B} → Fin q)).symm)
    (a b : {v // v ∉ B} → Fin q) :
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (fun x y : ↥(B \ A) → Fin q ↦ VR (x, a) (y, b))
      (Finset.univ.filter (fun e : ↥(B \ A) ↦ e.val ∈ D)) := by
  classical
  by_cases hq : q = 0
  · subst q
    exact isSupportedOn_of_subsingleton_siteConfig (n := fun _ : ↥(B \ A) ↦ 0)
      (fun x y : ↥(B \ A) → Fin 0 ↦ VR (x, a) (y, b))
      (Finset.univ.filter (fun e : ↥(B \ A) ↦ e.val ∈ D))
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    let g := ManyBody.threeCutEquiv (fun _ : V ↦ Fin q) hAB
    let ℓ₀ : A → Fin q := fun _ ↦ ⟨0, hqpos⟩
    have hslice (x y : ↥(B \ A) → Fin q) :
        VR (x, a) (y, b) = P (g.symm ((ℓ₀, x), a))
          (g.symm ((ℓ₀, y), b)) := by
      have h := congrFun (congrFun hVR ((ℓ₀, x), a)) ((ℓ₀, y), b)
      change P (g.symm ((ℓ₀, x), a)) (g.symm ((ℓ₀, y), b)) =
        (1 : Matrix (A → Fin q) (A → Fin q) ℂ) ℓ₀ ℓ₀ * VR (x, a) (y, b) at h
      simpa only [Matrix.one_apply_eq, one_mul] using h.symm
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨e, heD, hne⟩ := hxy
      have heD' : e.val ∉ D := by
        intro he
        exact heD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      change VR (x, a) (y, b) = 0
      rw [hslice x y]
      apply hP.1
      refine ⟨e.val, heD', ?_⟩
      rw [ManyBody.threeCutEquiv_symm_apply_of_mem_sdiff hAB e.property,
        ManyBody.threeCutEquiv_symm_apply_of_mem_sdiff hAB e.property]
      exact hne
    · intro x y x' y' h1 h2 h3 h4
      change VR (x, a) (y, b) = VR (x', a) (y', b)
      rw [hslice x y, hslice x' y']
      exact hP.apply_eq (threeCutEquiv_symm_agree_of_middle hAB D ℓ₀ x x' a h1)
        (threeCutEquiv_symm_agree_of_middle hAB D ℓ₀ y y' b h2)
        (threeCutEquiv_symm_coincide_iff hAB D ℓ₀ ℓ₀ x y x' y' a b h3 h4)

/-- Two middle factors with the same identity tensor lift are equal when an
actual middle site is supplied. This identifies the deliberately chosen
middle factor with the actual regional central operator in ALVV,
arXiv:1602.08828v2, equation H-mid-cut, lines 810–821, and Proposition 5.7,
lines 1324–1333. No positive-local-dimension hypothesis is required. -/
theorem eq_of_threeCut_middle_lift_eq
    {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (A B : Finset V) (e₀ : ↥(B \ A))
    (W M : Matrix (↥(B \ A) → Fin q) (↥(B \ A) → Fin q) ℂ)
    (hWM :
      ((1 : Matrix (A → Fin q) (A → Fin q) ℂ) ⊗ₖ W) ⊗ₖ
          (1 : Matrix ({v // v ∉ B} → Fin q) ({v // v ∉ B} → Fin q) ℂ) =
        ((1 : Matrix (A → Fin q) (A → Fin q) ℂ) ⊗ₖ M) ⊗ₖ
          (1 : Matrix ({v // v ∉ B} → Fin q) ({v // v ∉ B} → Fin q) ℂ)) :
    W = M := by
  classical
  by_cases hq : q = 0
  · subst q
    ext x y
    exact Fin.elim0 (x e₀)
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    let a : A → Fin q := fun _ ↦ ⟨0, hqpos⟩
    let r : {v // v ∉ B} → Fin q := fun _ ↦ ⟨0, hqpos⟩
    ext x y
    have hxy := congrFun (congrFun hWM ((a, x), r)) ((a, y), r)
    simpa only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
      one_mul, mul_one] using hxy

/-- Canonically placing an operator on the middle region `B \ A` gives the
corresponding middle factor in the three-region coordinates of `A ⊆ B`,
including empty regions and local dimension zero. Supporting locality algebra
for ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
theorem place_submatrix_threeCut
    {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {A B : Finset V} (hAB : A ⊆ B)
    (W : Matrix (↥(B \ A) → Fin q) (↥(B \ A) → Fin q) ℂ) :
    (ManyBody.place (X := fun _ ↦ Fin q) (B \ A) W).submatrix
        (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm
        (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm =
      ((1 : Matrix (A → Fin q) (A → Fin q) ℂ) ⊗ₖ W) ⊗ₖ
        (1 : Matrix ({v // v ∉ B} → Fin q) ({v // v ∉ B} → Fin q) ℂ) := by
  classical
  let g := ManyBody.threeCutEquiv (fun _ : V ↦ Fin q) hAB
  have hrestrict (t : A → Fin q) (e : ↥(B \ A) → Fin q)
      (r : {v // v ∉ B} → Fin q) :
      (fun v : ↥(B \ A) ↦ g.symm ((t, e), r) v) = e := by
    funext v
    exact ManyBody.threeCutEquiv_symm_apply_of_mem_sdiff hAB v.property
  ext ⟨⟨t, e⟩, r⟩ ⟨⟨t', e'⟩, r'⟩
  have hagree : (∀ v ∉ B \ A, g.symm ((t, e), r) v = g.symm ((t', e'), r') v) ↔
      t = t' ∧ r = r' := by
    constructor
    · intro h
      constructor
      · funext v
        have hvM : v.val ∉ B \ A := fun hv ↦ (Finset.mem_sdiff.mp hv).2 v.property
        have hp := h v.val hvM
        rw [ManyBody.threeCutEquiv_symm_apply_of_mem hAB v.property,
          ManyBody.threeCutEquiv_symm_apply_of_mem hAB v.property] at hp
        exact hp
      · funext v
        have hvM : v.val ∉ B \ A := fun hv ↦ v.property (Finset.mem_sdiff.mp hv).1
        have hp := h v.val hvM
        rw [ManyBody.threeCutEquiv_symm_apply_of_not_mem hAB v.property,
          ManyBody.threeCutEquiv_symm_apply_of_not_mem hAB v.property] at hp
        exact hp
    · rintro ⟨rfl, rfl⟩
      intro v hvM
      by_cases hvA : v ∈ A
      · rw [ManyBody.threeCutEquiv_symm_apply_of_mem hAB hvA,
          ManyBody.threeCutEquiv_symm_apply_of_mem hAB hvA]
      · have hvB : v ∉ B := fun hvB ↦ hvM (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩)
        rw [ManyBody.threeCutEquiv_symm_apply_of_not_mem hAB hvB,
          ManyBody.threeCutEquiv_symm_apply_of_not_mem hAB hvB]
  change ManyBody.place (X := fun _ ↦ Fin q) (B \ A) W
      (g.symm ((t, e), r)) (g.symm ((t', e'), r')) =
    ((1 : Matrix (A → Fin q) (A → Fin q) ℂ) t t' * W e e') *
      (1 : Matrix ({v // v ∉ B} → Fin q) ({v // v ∉ B} → Fin q) ℂ) r r'
  rw [ManyBody.place_apply, hrestrict t e r, hrestrict t' e' r']
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := hagree.mp h
    simp
  · rcases not_and_or.mp fun h' ↦ h (hagree.mpr h') with ht | hr
    · simp [Matrix.one_apply, ht]
    · simp [Matrix.one_apply, hr]

/-- The ordinary weighted sum is the weighted central term plus the two
strict window tails, supported separately on the left and right collars.
The weight of the central term is arbitrary. Supporting algebra for ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
theorem exists_weighted_ordinary_middle_eq_central_add_supported
    {E : Type*} [Finite E] {q ℓ : ℕ}
    (HM : TwoWindowLabel ℓ →
      Matrix (E → Fin q) (E → Fin q) ℂ)
    (p s : Fin (2 * ℓ))
    (z : TwoWindowLabel ℓ → ℂ)
    (CL CR : Finset E)
    (hL0 : HM (Sum.inr (0 : Fin 3)) = 0)
    (hR0 : HM (Sum.inr (2 : Fin 3)) = 0)
    (hleft0 : ∀ r : Fin (2 * ℓ), r ≤ p → HM (Sum.inl (Sum.inl r)) = 0)
    (hleftC : ∀ r : Fin (2 * ℓ), p < r →
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (HM (Sum.inl (Sum.inl r))) CL)
    (hright0 : ∀ r : Fin (2 * ℓ), s ≤ r → HM (Sum.inl (Sum.inr r)) = 0)
    (hrightC : ∀ r : Fin (2 * ℓ), r < s →
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (HM (Sum.inl (Sum.inr r))) CR) :
    let O : Finset (TwoWindowLabel ℓ) :=
      (Finset.univ.erase (Sum.inl (Sum.inl p))).erase (Sum.inl (Sum.inr s))
    ∃ KL KR : Matrix (E → Fin q) (E → Fin q) ℂ,
      (∑ i ∈ O, z i • HM i) =
          z (Sum.inr (1 : Fin 3)) • HM (Sum.inr (1 : Fin 3)) + KL + KR ∧
        ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) KL CL ∧
        ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) KR CR := by
  classical
  let := Fintype.ofFinite E
  intro O
  refine ⟨∑ r, z (Sum.inl (Sum.inl r)) • HM (Sum.inl (Sum.inl r)),
    ∑ r, z (Sum.inl (Sum.inr r)) • HM (Sum.inl (Sum.inr r)), ?_,
    sum_mem (S := ManyBody.supportedOperators (fun _ ↦ Fin q) CL) fun r _ ↦ ?_,
    sum_mem (S := ManyBody.supportedOperators (fun _ ↦ Fin q) CR) fun r _ ↦ ?_⟩
  · rw [Finset.sum_erase _ (by rw [hright0 s le_rfl, smul_zero]),
      Finset.sum_erase _ (by rw [hleft0 p le_rfl, smul_zero]), Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fin.sum_univ_three, hL0, hR0, smul_zero, smul_zero, zero_add, add_zero]
    abel
  · rcases le_or_gt r p with h | h
    · rw [hleft0 r h, smul_zero]
      exact zero_mem _
    · exact SMulMemClass.smul_mem _ (hleftC r h)
  · rcases le_or_gt s r with h | h
    · rw [hright0 r h, smul_zero]
      exact zero_mem _
    · exact SMulMemClass.smul_mem _ (hrightC r h)

end TNLean.MPS.AreaLaw

end
