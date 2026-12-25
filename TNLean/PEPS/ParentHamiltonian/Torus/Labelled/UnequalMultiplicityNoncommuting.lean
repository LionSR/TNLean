/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledPlaquetteParent

/-!
# Parent Hamiltonians that do not commute when the bond multiplicities differ

Let every bond space be `V` with a decomposition into an even and an odd sector, on which the
group `ℤ/2` acts by the trivial and by the sign representation, and let the site tensor be the
projection onto the even part of the four virtual legs. This is the isometric form of
arXiv:1010.3732, eq. `eq:topo-proj` (lines 1380–1392), for `G = ℤ/2`; both irreducible
representations occur as soon as both sectors are nonzero.

If the two sectors have different dimensions, no positive terms on two adjacent `2 × 2` plaquettes
whose kernels are the plaquette ground spaces commute
(`TNLean.PEPS.not_commute_place_torusLabelledPlaquetteParent_of_card_ne`). The source asserts
that the parent Hamiltonian at the isometric point commutes for all representations containing
every irreducible representation (lines 1389–1392), and that the multiplicities can be changed
within commuting Hamiltonians (lines 1503–1510).

**Local fix (parent Hamiltonians with unequal multiplicities):** the printed assertion is false,
and this module contains the counterexample; see
`docs/paper-gaps/spc11_unequal_multiplicity_parent_commutation.tex`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace TNLean.PEPS

/-- Let `A` and `B` be commuting matrices with `B` Hermitian. If `v` lies in the kernel of `B` and
`w` is the orthogonal projection of `v` onto the kernel of `A`, then `w` lies in the kernel of
`B`. -/
theorem mulVec_eq_zero_of_commute_of_projection {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hB : B.IsHermitian) (h : Commute A B) {v w : n → ℂ}
    (hv : B *ᵥ v = 0) (hw : A *ᵥ w = 0)
    (horth : ∀ u, A *ᵥ u = 0 → star u ⬝ᵥ v = star u ⬝ᵥ w) : B *ᵥ w = 0 := by
  have hstar (u z : n → ℂ) : star (B *ᵥ u) ⬝ᵥ z = star u ⬝ᵥ (B *ᵥ z) := by
    rw [Matrix.star_mulVec, hB.eq, Matrix.dotProduct_mulVec]
  have hz : A *ᵥ (B *ᵥ (B *ᵥ w)) = 0 := by
    simp only [Matrix.mulVec_mulVec]
    rw [(h.mul_right h).eq, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
  have := horth _ hz
  rw [hstar, hv, dotProduct_zero, hstar] at this
  exact dotProduct_star_self_eq_zero.mp (by rw [← this])

section Sectors

variable {V : Type*} (s : V → Bool)

/-- A virtual configuration of the four legs of a site is even if it contains an even number of
legs in the odd sector. -/
def EvenLegs (c : V × V × V × V) : Prop :=
  (s c.1 ^^ s c.2.1 ^^ s c.2.2.1 ^^ s c.2.2.2) = false

instance : DecidablePred (EvenLegs s) := fun _ ↦ inferInstanceAs (Decidable (_ = _))

/-- The projection onto the even part of the four virtual legs, with the virtual space of a site
identified with its physical space by `e`. Source: arXiv:1010.3732, eq. `eq:topo-proj`, lines
1380–1387, for `G = ℤ/2`. -/
def evenSiteTensor {d : ℕ} (e : V × V × V × V ≃ Fin d) (t r b l : V) (i : Fin d) : ℂ :=
  if EvenLegs s (t, r, b, l) ∧ e (t, r, b, l) = i then 1 else 0

/-- The site tensor is the average over `ℤ/2` of the group action: half the sum of the identity
and of the product of the four sign operators. -/
theorem evenSiteTensor_eq_average {d : ℕ} (e : V × V × V × V ≃ Fin d) (t r b l : V) (i : Fin d) :
    evenSiteTensor s e t r b l i =
      (1 + ∏ v : Fin 4, if s (![t, r, b, l] v) then (-1 : ℂ) else 1) / 2 *
        if e (t, r, b, l) = i then 1 else 0 := by
  have h : EvenLegs s (t, r, b, l) ↔ (s t ^^ s r ^^ s b ^^ s l) = false := Iff.rfl
  simp only [evenSiteTensor, h, Fin.prod_univ_four, Matrix.cons_val]
  rcases Bool.eq_false_or_eq_true (s t) with ht | ht <;>
    rcases Bool.eq_false_or_eq_true (s r) with hr | hr <;>
    rcases Bool.eq_false_or_eq_true (s b) with hb | hb <;>
    rcases Bool.eq_false_or_eq_true (s l) with hl | hl <;> simp [ht, hr, hb, hl]

end Sectors

section Plaquette

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
variable {V : Type*} [Fintype V] (s : V → Bool) {d : ℕ} (e : V × V × V × V ≃ Fin d)
local notation "TV" => TorusVertex width height

/-- All four corners of a plaquette are even. -/
private def EvenCorners (θ : Fin 4 × Fin 2 → V) (x : Fin 4 → V) : Prop :=
  ∀ i, EvenLegs s (plaquetteCornerTuple θ x i)

private instance (θ : Fin 4 × Fin 2 → V) : DecidablePred (EvenCorners s θ) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _, _))

/-- The physical configuration that is given by virtual labels on a plaquette and by `ρ`
elsewhere. -/
private def glue (q : TV) (θ : Fin 4 × Fin 2 → V) (x : Fin 4 → V) (ρ : TV → Fin d) : TV → Fin d :=
  fun v ↦ if h : v ∈ torusLabelledPlaquetteRegion q then
    e (plaquetteCornerTuple θ x ((torusLabelledPlaquetteCorner q).symm ⟨v, h⟩)) else ρ v

omit [NeZero width] [NeZero height] [Fintype V] in
private theorem glue_corner (q : TV) (θ : Fin 4 × Fin 2 → V) (x : Fin 4 → V) (ρ : TV → Fin d)
    (i : Fin 4) : glue e q θ x ρ (torusLabelledPlaquetteCorner q i) =
      e (plaquetteCornerTuple θ x i) := by
  simp [glue]

omit [Fintype V] in
private theorem plaquetteCornerTuple_injective {θ θ' : Fin 4 × Fin 2 → V} {x x' : Fin 4 → V}
    (h : ∀ i, plaquetteCornerTuple θ x i = plaquetteCornerTuple θ' x' i) : θ = θ' ∧ x = x' := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [plaquetteCornerTuple, Prod.mk.injEq] at h0 h1 h2 h3
  constructor
  · funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp_all
  · funext i; fin_cases i <;> simp_all

omit [NeZero width] [NeZero height] in
private theorem openWeight_evenSiteTensor (q : TV) (θ : Fin 4 × Fin 2 → V)
    (σ : RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) :
    torusLabelledPlaquetteOpenWeight (evenSiteTensor s e) q θ σ =
      ∑ x, if EvenCorners s θ x ∧
        ∀ i, e (plaquetteCornerTuple θ x i) = σ (torusLabelledPlaquetteCorner q i)
        then (1 : ℂ) else 0 := by
  classical
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [evenSiteTensor, Prod.mk.eta, Fintype.prod_boole, forall_and]
  exact if_congr Iff.rfl rfl rfl

/-- A vector in the kernel of a plaquette term takes the same value on two even configurations
that differ only on the inner bonds. -/
private theorem eq_of_place_mulVec_eq_zero (q : TV)
    {P : Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ}
    (hP : IsTorusLabelledPlaquetteParent (evenSiteTensor s e) q P) {u : (TV → Fin d) → ℂ}
    (hu : ManyBody.place (X := fun _ ↦ Fin d) (torusLabelledPlaquetteRegion q) P *ᵥ u = 0)
    (θ : Fin 4 × Fin 2 → V) {x x' : Fin 4 → V} (hx : EvenCorners s θ x)
    (hx' : EvenCorners s θ x') (ρ : TV → Fin d) :
    u (glue e q θ x ρ) = u (glue e q θ x' ρ) := by
  classical
  have h := (place_torusLabelledPlaquetteParent_mulVec_eq_zero_iff _ q hP u).mp hu fun v ↦ ρ v
  let c (y : Fin 4 → V) : RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q) :=
    fun v ↦ e (plaquetteCornerTuple θ y ((torusLabelledPlaquetteCorner q).symm v))
  have hc (y : Fin 4 → V) :
      assembleRegionσ (torusLabelledPlaquetteRegion q) (c y) (fun v ↦ ρ v) = glue e q θ y ρ := by
    funext v
    by_cases hv : v ∈ torusLabelledPlaquetteRegion q <;> simp [assembleRegionσ, glue, c, hv]
  have key : ∀ f ∈ torusLabelledPlaquetteGroundSpace (evenSiteTensor s e) q,
      f (c x) = f (c x') := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨θ', rfl⟩ := hf
      have hval (y : Fin 4 → V) (hy : EvenCorners s θ y) :
          torusLabelledPlaquetteOpenWeight (evenSiteTensor s e) q θ' (c y) =
            if θ' = θ then 1 else 0 := by
        rw [openWeight_evenSiteTensor]
        by_cases hθ : θ' = θ
        · subst hθ
          rw [ite_eq_left rfl, Finset.sum_eq_single y]
          · simp [c, hy]
          · intro z _ hz
            refine ite_eq_right fun ⟨_, h⟩ ↦ hz (plaquetteCornerTuple_injective (θ := θ')
              (θ' := θ') fun i ↦ e.injective (by simpa [c] using h i)).2
          · simp
        · rw [ite_eq_right hθ]
          exact Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun ⟨_, h⟩ ↦
            hθ (plaquetteCornerTuple_injective fun i ↦ e.injective (by simpa [c] using h i)).1
      rw [hval x hx, hval x' hx']
    | zero => rfl
    | add f g _ _ hf hg => simp [hf, hg]
    | smul a f _ hf => simp [hf]
  simpa only [hc] using key _ h

/-- The sum of the even configurations with fixed outer bonds lies in the kernel of the plaquette
term. -/
private theorem place_mulVec_sum_glue (q : TV)
    {P : Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ}
    (hP : IsTorusLabelledPlaquetteParent (evenSiteTensor s e) q P)
    (θ : Fin 4 × Fin 2 → V) (ρ : TV → Fin d) :
    ManyBody.place (X := fun _ ↦ Fin d) (torusLabelledPlaquetteRegion q) P *ᵥ
      (∑ x, if EvenCorners s θ x then Pi.single (glue e q θ x ρ) (1 : ℂ) else 0) = 0 := by
  classical
  refine (place_torusLabelledPlaquetteParent_mulVec_eq_zero_iff _ q hP _).mpr fun τ ↦ ?_
  have hval (σ : RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) :
      (∑ x, if EvenCorners s θ x then Pi.single (glue e q θ x ρ) (1 : ℂ) else 0 :
        (TV → Fin d) → ℂ) (assembleRegionσ (torusLabelledPlaquetteRegion q) σ τ) =
      if (∀ v, τ v = ρ v) then
        torusLabelledPlaquetteOpenWeight (evenSiteTensor s e) q θ σ else 0 := by
    have hiff (x : Fin 4 → V) :
        assembleRegionσ (torusLabelledPlaquetteRegion q) σ τ = glue e q θ x ρ ↔
          (∀ v, τ v = ρ v) ∧
            ∀ i, e (plaquetteCornerTuple θ x i) = σ (torusLabelledPlaquetteCorner q i) := by
      constructor
      · intro h
        refine ⟨fun v ↦ ?_, fun i ↦ ?_⟩
        · have hv := (Finset.mem_sdiff.mp v.property).2
          simpa [assembleRegionσ, glue, hv] using congrFun h v
        · have := congrFun h (torusLabelledPlaquetteCorner q i)
          rw [glue_corner] at this
          simpa [assembleRegionσ] using this.symm
      · rintro ⟨h₁, h₂⟩; funext v
        by_cases hv : v ∈ torusLabelledPlaquetteRegion q
        · simpa [assembleRegionσ, glue, hv] using
            (h₂ ((torusLabelledPlaquetteCorner q).symm ⟨v, hv⟩)).symm
        · simpa [assembleRegionσ, glue, hv] using h₁ ⟨v, by simp [hv]⟩
    rw [Finset.sum_apply, openWeight_evenSiteTensor]
    by_cases hτ : ∀ v, τ v = ρ v
    · rw [ite_eq_left hτ]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : EvenCorners s θ x <;> simp [hx, Pi.single_apply, hiff, hτ]
    · rw [ite_eq_right hτ]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : EvenCorners s θ x
      · rw [ite_eq_left hx, Pi.single_eq_of_ne fun h ↦ hτ ((hiff x).mp h).1]
      · simp [hx]
  simp only [hval]
  by_cases hτ : ∀ v, τ v = ρ v
  · simp only [ite_eq_left hτ]; exact Submodule.subset_span (Set.mem_range_self θ)
  · simp only [ite_eq_right hτ]; exact zero_mem _

/-! ### Two adjacent plaquettes -/

/-- The outer labels of the left plaquette, given the inner labels of the right one. -/
private def leftOuter (z u : V) (y : V × V × V) : Fin 4 × Fin 2 → V
  | (1, 0) => y.1 | (1, 1) => u | (2, 0) => u | (2, 1) => y.2.2 | _ => z

/-- The outer labels of the right plaquette, given the inner labels of the left one. -/
private def rightOuter (z u : V) (x : V × V × V) : Fin 4 × Fin 2 → V
  | (0, 0) => u | (0, 1) => x.1 | (3, 0) => u | (3, 1) => x.2.1 | _ => z

/-- The inner labels of the left plaquette; the second one is the shared bond. -/
private def leftInner (k : (V × V × V) × V) : Fin 4 → V := ![k.1.1, k.2, k.1.2.1, k.1.2.2]

/-- The inner labels of the right plaquette; the last one is the shared bond. -/
private def rightInner (k : (V × V × V) × V) : Fin 4 → V := ![k.1.1, k.1.2.1, k.1.2.2, k.2]

/-- The configuration of two adjacent plaquettes with inner labels `x` on the left, `y` on the
right and `m` on the shared bond. -/
private def pairConfig (z u : V) (p : TV) (x : V × V × V) (m : V) (y : V × V × V) : TV → Fin d :=
  glue e (p.1 + 1, p.2) (rightOuter z u x) (rightInner (y, m))
    (glue e p (leftOuter z u y) (leftInner (x, m)) fun _ ↦ e (z, z, z, z))

section Geometry

omit [NeZero width] [NeZero height] [Fintype V] in
private theorem pairConfig_eq_right (z u : V) (p : TV) (x : V × V × V) (m m₀ : V)
    (y y₀ : V × V × V) :
    pairConfig e z u p x m y =
      glue e (p.1 + 1, p.2) (rightOuter z u x) (rightInner (y, m))
        (pairConfig e z u p x m₀ y₀) := by
  funext v
  by_cases hq : v ∈ torusLabelledPlaquetteRegion (p.1 + 1, p.2)
  · simp [pairConfig, glue, hq]
  · by_cases hp : v ∈ torusLabelledPlaquetteRegion p
    · obtain ⟨i, hi⟩ := (torusLabelledPlaquetteCorner p).surjective ⟨v, hp⟩
      obtain rfl : v = torusLabelledPlaquetteCorner p i := (congrArg Subtype.val hi).symm
      simp only [pairConfig, glue, dite_eq_right hq, dite_eq_left hp, Subtype.coe_eta,
        Equiv.symm_apply_apply]
      fin_cases i
      · rfl
      · exact absurd (torusLabelledPlaquetteCorner (p.1 + 1, p.2) 0).property hq
      · exact absurd (torusLabelledPlaquetteCorner (p.1 + 1, p.2) 3).property hq
      · rfl
    · simp [pairConfig, glue, hq, hp]

omit [NeZero width] [NeZero height] [Fintype V] in
private theorem pairConfig_eq_left (z u : V) (p : TV) (x x₀ : V × V × V) (m m₀ : V)
    (y : V × V × V) (hw : 2 < width) :
    pairConfig e z u p x m y =
      glue e p (leftOuter z u y) (leftInner (x, m)) (pairConfig e z u p x₀ m₀ y) := by
  have h2 : (2 : ZMod width) ≠ 0 := by
    intro h; exact absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 width).mp
      (by exact_mod_cast h))) (by omega)
  have h2' : (1 + 1 : ZMod width) ≠ 0 := by rwa [one_add_one_eq_two]
  funext v
  by_cases hq : v ∈ torusLabelledPlaquetteRegion (p.1 + 1, p.2)
  · obtain ⟨i, hi⟩ := (torusLabelledPlaquetteCorner (p.1 + 1, p.2)).surjective ⟨v, hq⟩
    obtain rfl : v = torusLabelledPlaquetteCorner (p.1 + 1, p.2) i := (congrArg Subtype.val hi).symm
    rw [pairConfig, glue_corner]
    fin_cases i
    · exact (glue_corner e p (leftOuter z u y) (leftInner (x, m)) _ 1).symm
    · have hp : ((torusLabelledPlaquetteCorner (p.1 + 1, p.2) 1 : _) : TV) ∉
          torusLabelledPlaquetteRegion p := by
        simp [torusLabelledPlaquetteCorner, mem_torusLabelledPlaquetteRegion_iff, add_assoc, h2']
      simp only [Fin.mk_one, Fin.isValue] at hq ⊢
      rw [glue, dite_eq_right hp, pairConfig, glue_corner]; rfl
    · have hp : ((torusLabelledPlaquetteCorner (p.1 + 1, p.2) 2 : _) : TV) ∉
          torusLabelledPlaquetteRegion p := by
        simp [torusLabelledPlaquetteCorner, mem_torusLabelledPlaquetteRegion_iff, add_assoc, h2']
      change _ = glue _ _ _ _ _ ((torusLabelledPlaquetteCorner (p.1 + 1, p.2) 2 : _) : TV)
      rw [glue, dite_eq_right hp, pairConfig, glue_corner]; rfl
    · exact (glue_corner e p (leftOuter z u y) (leftInner (x, m)) _ 2).symm
  · by_cases hp : v ∈ torusLabelledPlaquetteRegion p
    · simp [pairConfig, glue, hq, hp]
    · simp [pairConfig, glue, hq, hp]

end Geometry

omit [NeZero width] [NeZero height] [Fintype V] in
private theorem pairConfig_injective (z u : V) (p : TV) (hw : 2 < width) {x x' y y' : V × V × V}
    {m m' : V} (h : pairConfig e z u p x m y = pairConfig e z u p x' m' y') :
    x = x' ∧ m = m' ∧ y = y' := by
  have hl : leftOuter z u y = leftOuter z u y' ∧ leftInner (x, m) = leftInner (x', m') := by
    refine plaquetteCornerTuple_injective fun i ↦ e.injective ?_
    have := congrFun h (torusLabelledPlaquetteCorner p i)
    rwa [pairConfig_eq_left e z u p x x m m y hw, pairConfig_eq_left e z u p x' x' m' m' y' hw,
      glue_corner, glue_corner] at this
  have hr : rightOuter z u x = rightOuter z u x' ∧ rightInner (y, m) = rightInner (y', m') := by
    refine plaquetteCornerTuple_injective fun i ↦ e.injective ?_
    have := congrFun h (torusLabelledPlaquetteCorner (p.1 + 1, p.2) i)
    rwa [pairConfig_eq_right e z u p x m m y y, pairConfig_eq_right e z u p x' m' m' y' y',
      glue_corner, glue_corner] at this
  have h0 := congrFun hl.2 0; have h1 := congrFun hl.2 1; have h2 := congrFun hl.2 2
  have h3 := congrFun hl.2 3; have k0 := congrFun hr.2 0; have k1 := congrFun hr.2 1
  have k2 := congrFun hr.2 2
  simp only [leftInner, rightInner, Matrix.cons_val] at h0 h1 h2 h3 k0 k1 k2
  exact ⟨Prod.ext h0 (Prod.ext h2 h3), h1, Prod.ext k0 (Prod.ext k1 k2)⟩

omit [Fintype V] in
private theorem leftInner_bijective : Function.Bijective (leftInner (V := V)) := by
  refine ⟨fun k k' h ↦ ?_, fun x ↦ ⟨((x 0, x 2, x 3), x 1), by funext i; fin_cases i <;> rfl⟩⟩
  exact Prod.ext (Prod.ext (congrFun h 0) (Prod.ext (congrFun h 2) (congrFun h 3))) (congrFun h 1)

omit [Fintype V] in
private theorem rightInner_bijective : Function.Bijective (rightInner (V := V)) := by
  refine ⟨fun k k' h ↦ ?_, fun x ↦ ⟨((x 0, x 1, x 2), x 3), by funext i; fin_cases i <;> rfl⟩⟩
  exact Prod.ext (Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))) (congrFun h 3)

private theorem card_inner (f : Bool → Bool) :
    (Finset.univ.filter fun k : (V × V × V) × V ↦
      s k.1.2.2 = s k.1.1 ∧ s k.1.2.1 = s k.1.1 ∧ s k.2 = f (s k.1.1)).card =
      ∑ a, (Finset.univ.filter (s · = a)).card ^ 3 * (Finset.univ.filter (s · = f a)).card := by
  calc _ = ∑ k : (V × V × V) × V, ∑ a, (if s k.1.1 = a then 1 else 0) *
        ((if s k.1.2.1 = a then 1 else 0) * (if s k.1.2.2 = a then 1 else 0)) *
          (if s k.2 = f a then 1 else 0) := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single (s k.1.1) (fun a _ ha ↦ by simp [Ne.symm ha]) (by simp)]
        by_cases h1 : s k.1.2.2 = s k.1.1 <;> by_cases h2 : s k.1.2.1 = s k.1.1 <;> simp [h1, h2]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have key (g h : V → ℕ) : ∑ k : (V × V × V) × V, g k.1.1 * (g k.1.2.1 * g k.1.2.2) * h k.2 =
            (∑ v, g v) ^ 3 * ∑ v, h v := by
          simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        simp only [Finset.card_filter]
        exact key (fun v ↦ if s v = a then 1 else 0) fun v ↦ if s v = f a then 1 else 0

/-- **Parent terms of adjacent plaquettes do not commute when the two irreducible representations
of `ℤ/2` have different multiplicities.** Let the bond space `V` be the sum of an even and an odd
sector, both nonzero, and let every site of a torus of width at least three carry the projection
onto the even part of its four legs. If the sectors have different dimensions, then positive terms
on two horizontally adjacent plaquettes whose kernels are the plaquette ground spaces never commute.

Source: arXiv:1010.3732, lines 1389–1392 and 1503–1510, where the opposite is asserted. -/
theorem not_commute_place_torusLabelledPlaquetteParent_of_card_ne
    (hw : 2 < width) (h₀ : ∃ v, s v = false) (h₁ : ∃ v, s v = true)
    (hne : (Finset.univ.filter (s · = false)).card ≠ (Finset.univ.filter (s · = true)).card)
    (p : TV)
    {P : Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion p))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion p)) ℂ}
    {Q : Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion (p.1 + 1, p.2)))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion (p.1 + 1, p.2))) ℂ}
    (hP : IsTorusLabelledPlaquetteParent (evenSiteTensor s e) p P)
    (hQ : IsTorusLabelledPlaquetteParent (evenSiteTensor s e) (p.1 + 1, p.2) Q) :
    ¬ Commute (ManyBody.place (X := fun _ : TV ↦ Fin d) (torusLabelledPlaquetteRegion p) P)
      (ManyBody.place (X := fun _ : TV ↦ Fin d)
        (torusLabelledPlaquetteRegion (p.1 + 1, p.2)) Q) := by
  classical
  intro hcomm
  obtain ⟨z, hz⟩ := h₀
  obtain ⟨u, hu⟩ := h₁
  let x₀ : V × V × V := (z, z, z)
  let c := pairConfig e z u p
  let L (y : V × V × V) (k : (V × V × V) × V) : Prop :=
    EvenCorners s (leftOuter z u y) (leftInner k)
  let R (k : (V × V × V) × V) : Prop := EvenCorners s (rightOuter z u x₀) (rightInner k)
  have hL (y k) : L y k ↔ s k.1.2.2 = s k.1.1 ∧ s k.1.2.1 = s k.1.1 ∧
      s k.2 = !(s y.1 ^^ s k.1.1) ∧ s y.1 = s y.2.2 := by
    have h : L y k ↔ (s k.1.2.2 ^^ s k.1.1 ^^ s z ^^ s z) = false ∧
        (s k.2 ^^ s y.1 ^^ s u ^^ s k.1.1) = false ∧
        (s u ^^ s y.2.2 ^^ s k.2 ^^ s k.1.2.1) = false ∧
        (s z ^^ s k.1.2.1 ^^ s k.1.2.2 ^^ s z) = false :=
      ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
    rw [h, hz, hu]
    generalize s k.1.1 = a, s k.1.2.1 = b, s k.1.2.2 = b', s k.2 = m, s y.1 = y₁, s y.2.2 = y₂
    revert a b b' m y₁ y₂; decide
  have hR (k) : R k ↔ s k.1.1 = s k.1.2.1 ∧ s k.1.2.2 = s k.1.2.1 ∧ s k.2 = !(s k.1.1) := by
    have h : R k ↔ (s k.2 ^^ s k.1.1 ^^ s u ^^ s z) = false ∧
        (s k.1.2.1 ^^ s z ^^ s z ^^ s k.1.1) = false ∧
        (s z ^^ s z ^^ s k.1.2.1 ^^ s k.1.2.2) = false ∧
        (s u ^^ s k.1.2.2 ^^ s k.2 ^^ s z) = false :=
      ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
    rw [h, hz, hu]
    generalize s k.1.1 = a, s k.1.2.1 = b, s k.1.2.2 = b', s k.2 = m
    revert a b b' m; decide
  let n (y : V × V × V) : ℂ := (Finset.univ.filter fun m ↦ R (y, m)).card
  let N (y : V × V × V) : ℂ := (Finset.univ.filter (L y)).card
  let W (y : V × V × V) : (TV → Fin d) → ℂ :=
    ∑ k, if L y k then Pi.single (c k.1 k.2 y) 1 else 0
  let v : (TV → Fin d) → ℂ := ∑ y, ∑ m, if R (y, m) then Pi.single (c x₀ m y) 1 else 0
  let w : (TV → Fin d) → ℂ := ∑ y, (n y / N y) • W y
  have hPW (y) : ManyBody.place (X := fun _ : TV ↦ Fin d) (torusLabelledPlaquetteRegion p) P *ᵥ
      W y = 0 := by
    have h := place_mulVec_sum_glue s e p hP (leftOuter z u y) (c x₀ z y)
    rw [← (leftInner_bijective (V := V)).sum_comp] at h
    simpa only [W, L, c, ← pairConfig_eq_left e z u p _ x₀ _ z y hw] using h
  have hv : ManyBody.place (X := fun _ : TV ↦ Fin d)
      (torusLabelledPlaquetteRegion (p.1 + 1, p.2)) Q *ᵥ v = 0 := by
    have h := place_mulVec_sum_glue s e _ hQ (rightOuter z u x₀) (c x₀ z x₀)
    rw [← (rightInner_bijective (V := V)).sum_comp, Fintype.sum_prod_type] at h
    simpa only [v, R, c, ← pairConfig_eq_right e z u p x₀ _ z _ x₀] using h
  have hwP : ManyBody.place (X := fun _ : TV ↦ Fin d) (torusLabelledPlaquetteRegion p) P *ᵥ
      w = 0 := by
    simp only [w, Matrix.mulVec_sum, Matrix.mulVec_smul, hPW, smul_zero, Finset.sum_const_zero]
  have hRL {y m} (h : R (y, m)) : L y (x₀, m) := by
    rw [hR] at h; rw [hL]; simp_all [x₀]
  have horth (f : (TV → Fin d) → ℂ)
      (hf : ManyBody.place (X := fun _ : TV ↦ Fin d) (torusLabelledPlaquetteRegion p) P *ᵥ f = 0) :
      star f ⬝ᵥ v = star f ⬝ᵥ w := by
    simp only [v, w, W, dotProduct_sum, dotProduct_smul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : ∃ m, R (y, m)
    · obtain ⟨m₀, hm₀⟩ := hy
      have hκ (k) (hk : L y k) : f (c k.1 k.2 y) = f (c x₀ m₀ y) := by
        have h := eq_of_place_mulVec_eq_zero s e p hP hf (leftOuter z u y) hk (hRL hm₀) (c x₀ z y)
        simpa only [c, ← pairConfig_eq_left e z u p _ x₀ _ z y hw] using h
      have hN : N y ≠ 0 := Nat.cast_ne_zero.mpr
        (Finset.card_pos.mpr ⟨(x₀, m₀), by simpa using hRL hm₀⟩).ne'
      have h₁ : ∑ m, star f ⬝ᵥ (if R (y, m) then Pi.single (c x₀ m y) 1 else 0) =
          n y * star (f (c x₀ m₀ y)) := by
        simp only [n, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : R (y, m)
        · simp [hm, hκ _ (hRL hm)]
        · simp [hm]
      have h₂ : ∑ k, star f ⬝ᵥ (if L y k then Pi.single (c k.1 k.2 y) 1 else 0) =
          N y * star (f (c x₀ m₀ y)) := by
        simp only [N, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : L y k
        · simp [hk, hκ _ hk]
        · simp [hk]
      rw [h₁, h₂, smul_eq_mul]; field_simp
    · push Not at hy
      simp [n, hy]
  have hwQ := mulVec_eq_zero_of_commute_of_projection
    (ManyBody.isHermitian_place hQ.1.isHermitian) hcomm hv hwP horth
  have hval {y m} (h : L y (x₀, m)) : w (c x₀ m y) = n y / N y := by
    simp only [w, W, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y, Finset.sum_eq_single (x₀, m)]
    · simp [h]
    · intro k _ hk
      by_cases hLk : L y k
      · rw [ite_eq_left hLk, Pi.single_eq_of_ne]
        intro h'; obtain ⟨h1, h2, -⟩ := pairConfig_injective e z u p hw h'
        exact hk (Prod.ext h1.symm h2.symm)
      · simp [hLk]
    · simp
    · intro y' _ hy'
      rw [Finset.sum_eq_zero, mul_zero]
      intro k _
      by_cases hLk : L y' k
      · rw [ite_eq_left hLk, Pi.single_eq_of_ne]
        intro h'; exact hy' (pairConfig_injective e z u p hw h').2.2.symm
      · simp [hLk]
    · simp
  have h1 : R ((u, u, u), z) := (hR _).mpr (by simp [hz, hu])
  have h2 : R ((z, z, z), u) := (hR _).mpr (by simp [hz, hu])
  have heq : w (c x₀ z (u, u, u)) = w (c x₀ u (z, z, z)) := by
    have h := eq_of_place_mulVec_eq_zero s e _ hQ hwQ (rightOuter z u x₀) h1 h2 (c x₀ z x₀)
    simpa only [c, ← pairConfig_eq_right e z u p x₀ _ z _ x₀] using h
  rw [hval (hRL h1), hval (hRL h2)] at heq
  set D₀ := (Finset.univ.filter (s · = false)).card
  set D₁ := (Finset.univ.filter (s · = true)).card
  have hD₀ : 0 < D₀ := Finset.card_pos.mpr ⟨z, by simp [hz]⟩
  have hD₁ : 0 < D₁ := Finset.card_pos.mpr ⟨u, by simp [hu]⟩
  have n1 : n (u, u, u) = D₀ := by simp [n, hR, hu, D₀]
  have n2 : n (z, z, z) = D₁ := by simp [n, hR, hz, D₁]
  have N1 : N (u, u, u) = D₀ ^ 4 + D₁ ^ 4 := by
    have := card_inner s id
    simp only [N, hL, hu, Bool.true_xor, Bool.not_not, and_true]
    simp only [id, Fintype.sum_bool] at this
    rw [this]; push_cast; ring
  have N2 : N (z, z, z) = D₀ ^ 3 * D₁ + D₁ ^ 3 * D₀ := by
    have := card_inner s not
    simp only [N, hL, hz, Bool.false_xor, and_true]
    simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false] at this
    rw [this]; push_cast; ring
  rw [n1, n2, N1, N2] at heq
  have hℕ : D₀ * (D₀ ^ 3 * D₁ + D₁ ^ 3 * D₀) = D₁ * (D₀ ^ 4 + D₁ ^ 4) := by
    have e1 : (D₀ ^ 4 + D₁ ^ 4 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : D₀ ^ 4 + D₁ ^ 4 ≠ 0)
    have e2 : (D₀ ^ 3 * D₁ + D₁ ^ 3 * D₀ : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : D₀ ^ 3 * D₁ + D₁ ^ 3 * D₀ ≠ 0)
    exact_mod_cast (div_eq_div_iff e1 e2).mp heq
  have hsq : D₁ ^ 3 * D₀ ^ 2 = D₁ ^ 3 * D₁ ^ 2 := by nlinarith
  exact hne (Nat.pow_left_injective two_ne_zero (Nat.eq_of_mul_eq_mul_left (by positivity) hsq))

end Plaquette

end TNLean.PEPS
