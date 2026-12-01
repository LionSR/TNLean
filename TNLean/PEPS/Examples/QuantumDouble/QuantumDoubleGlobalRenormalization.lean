/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleRenormalization
import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleTorusKernel
import TNLean.PEPS.Graph.Torus.KitaevPeriodicTiling
import TNLean.Algebra.EndpointEmbeddingMatrix

/-!
# Global torus checkerboard renormalization from elementary tensors T to K

SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2880–2923: on the doubled-period
fine torus `(2w) × (2h)` for an arbitrary finite (possibly nonabelian) group
`G`, the elementary tensors `T(r, r'; s, s'; x) = δ_{r,r'} δ_{s,s'} δ_{x, sr⁻¹}`
are placed with the four rotated corner orientations determined by the disjoint
`2 × 2` periodic checkerboard tiling `kitaevPeriodicTilingEquiv`.

1. By an exact bijection of all `2(2w)(2h)` fine bonds with four internal bonds
   and four doubled crossing bonds per coarse block, the fine torus contraction
   (with arbitrary seam closures `(g, h)`) equals the periodic contraction of the
   actual four-site elementary blocks `quantumDoubleElementaryBlock`.
2. Applying the nonabelian virtual pair transformation `D(a, b) = (a, b⁻¹ a)`
   globally to every coarse doubled bond explicitly separates all `2wh` surplus
   virtual registers as `∏_v δ_{hd_v, 1} δ_{vd_v, 1}` before collapsing with
   scalar factor `1`.
3. Applying the per-block physical unitary `quantumDoubleRenormPhysical` across
   all `wh` coarse sites gives a global physical unitary mapping the fine
   elementary torus state to `∏_v δ_{(y_v)_4, 1}` times the coarse contraction
   of the three-spin reduced tensor `R` (and `|G|^(wh/2)` times the coarse
   contraction of the exact coisometry `|G|⁻¹/² R`), retaining all redundant
   physical holonomy registers explicitly.
4. Composing with the per-block reconstruction yields the pure per-spin
   inversion unitary `J^{\otimes 4wh}` (plus `2 × 2` spin regrouping), which
   maps the fine elementary torus closure `(g, h)` identically to the coarse
   clockwise `K`-tensor torus closure `torusGClosure (rightRegularMatrix G)
   (quantumDoubleKTensor G) g h`.

For `3 ≤ w, h` and commuting `(g, h)`, every globally renormalized elementary
torus closure lies in `ker (quantumDoubleKHamiltonian G w h)`, and their span
equals the entire ground space.

See `docs/paper-gaps/scp10_quantum_double_local_hamiltonian.tex`.
-/

noncomputable section

open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
local notation "TV" => TorusVertex width height
local notation "FV" => TorusVertex (width * 2) (height * 2)

section FineElementary

variable {G : Type*} [Group G] [DecidableEq G]

/-- The four 90-degree cyclic rotations of the elementary tensor `T`, ordered
clockwise around an `A`-plaquette (`0 = NE`, `1 = SE`, `2 = SW`, `3 = NW`),
with virtual legs ordered `(top, right, down, left)`.
SCP10, arXiv:1001.3807v3, lines 2886–2911. -/
def quantumDoubleElementaryCorner (i : Fin 4) (t r b l x : G) : ℂ :=
  match i with
  | 0 => quantumDoubleElementaryTensor t l r b x
  | 1 => quantumDoubleElementaryTensor r t b l x
  | 2 => quantumDoubleElementaryTensor b r l t x
  | 3 => quantumDoubleElementaryTensor l b t r x

/-- The checkerboard corner type of a fine torus site in the disjoint `2 × 2`
periodic tiling. -/
def quantumDoublePeriodicCorner (p : FV) : Fin 4 :=
  ((kitaevPeriodicTilingEquiv (width := width) (height := height)).symm p).2

/-- Horizontal fine-lattice steps alternate corners consistently across seams:
`0 ↔ 3` (NE ↔ NW) and `1 ↔ 2` (SE ↔ SW). -/
theorem quantumDoublePeriodicCorner_right (p : FV) :
    quantumDoublePeriodicCorner (width := width) (height := height) (p.1 + 1, p.2) =
      ![3, 2, 1, 0] (quantumDoublePeriodicCorner (width := width) (height := height) p) := by
  obtain ⟨q, rfl⟩ :=
    (kitaevPeriodicTilingEquiv (width := width) (height := height)).surjective p
  rw [← kitaevPeriodicTilingEquiv_right]
  simp only [quantumDoublePeriodicCorner, Equiv.symm_apply_apply]
  rcases q with ⟨v, i⟩
  fin_cases i <;> rfl

/-- Vertical fine-lattice steps alternate corners consistently across seams:
`0 ↔ 1` (NE ↔ SE) and `2 ↔ 3` (SW ↔ NW). -/
theorem quantumDoublePeriodicCorner_up (p : FV) :
    quantumDoublePeriodicCorner (width := width) (height := height) (p.1, p.2 + 1) =
      ![1, 0, 3, 2] (quantumDoublePeriodicCorner (width := width) (height := height) p) := by
  obtain ⟨q, rfl⟩ :=
    (kitaevPeriodicTilingEquiv (width := width) (height := height)).surjective p
  rw [← kitaevPeriodicTilingEquiv_up]
  simp only [quantumDoublePeriodicCorner, Equiv.symm_apply_apply]
  rcases q with ⟨v, i⟩
  fin_cases i <;> rfl

/-- The globally tiled elementary tensor placed at every site of the
`(2w) × (2h)` fine torus. SCP10, arXiv:1001.3807v3, lines 2886–2911. -/
def quantumDoublePeriodicElementarySite (σ : FV → G) (p : FV)
    (c : G × G × G × G) : ℂ :=
  quantumDoubleElementaryCorner
    (quantumDoublePeriodicCorner (width := width) (height := height) p)
    c.1 c.2.1 c.2.2.1 c.2.2.2 (σ p)

variable [Fintype G]

/-- The fine-torus elementary checkerboard state with right-regular seam
closures `(g, h)`. At `(g, h) = (1, 1)` this is the untwisted fine checkerboard
PEPS contraction. -/
def quantumDoublePeriodicElementaryClosure (g h : G) (σ : FV → G) : ℂ :=
  torusBondNetwork
    (quantumDoublePeriodicElementarySite (width := width) (height := height) σ)
    (torusHorizontalClosure (rightRegularMatrix G) h)
    (torusVerticalClosure (rightRegularMatrix G) g)

/-- Doubled coarse bond labels read clockwise around block `v`, with the
horizontal and vertical seam shifts `h, g` attached to the east and south
crossing pairs. -/
def quantumDoublePeriodicBlockBoundary (g h : G)
    (hb vb : TV → G × G) (v : TV) : QuantumDoubleRenormBoundary G :=
  (vb v,
   ((hb v).1 * torusHorizontalClosureElement h v,
    (hb v).2 * torusHorizontalClosureElement h v),
   ((vb (v.1, v.2 - 1)).2 * torusVerticalClosureElement g (v.1, v.2 - 1),
    (vb (v.1, v.2 - 1)).1 * torusVerticalClosureElement g (v.1, v.2 - 1)),
   (hb (v.1 - 1, v.2)).swap)

/-- Contraction of the `2 × 2` elementary blocks over all doubled coarse bonds
on the periodic torus. -/
def quantumDoublePeriodicBlockedCoeff (g h : G)
    (τ : QuantumDoubleKLatticeConfig width height G) : ℂ :=
  ∑ hb : TV → G × G, ∑ vb : TV → G × G,
    ∏ v : TV, quantumDoubleElementaryBlock
      (quantumDoublePeriodicBlockBoundary g h hb vb v) (τ v)

omit [DecidableEq G] [Fintype G] in
/-- Regroup fine physical spins on the `(2w) × (2h)` torus into clockwise
four-spin tuples `(NE, SE, SW, NW)` on the coarse `w × h` torus. -/
def quantumDoublePhysicalBlockingEquiv :
    (FV → G) ≃ QuantumDoubleKLatticeConfig width height G where
  toFun σ v :=
    (σ (kitaevPeriodicTilingEquiv (v, 0)),
     σ (kitaevPeriodicTilingEquiv (v, 1)),
     σ (kitaevPeriodicTilingEquiv (v, 2)),
     σ (kitaevPeriodicTilingEquiv (v, 3)))
  invFun τ p :=
    let q := (kitaevPeriodicTilingEquiv (width := width) (height := height)).symm p
    match q.2 with
    | 0 => (τ q.1).1
    | 1 => (τ q.1).2.1
    | 2 => (τ q.1).2.2.1
    | 3 => (τ q.1).2.2.2
  left_inv σ := by
    funext p
    obtain ⟨⟨v, i⟩, rfl⟩ :=
      (kitaevPeriodicTilingEquiv (width := width) (height := height)).surjective p
    simp only [Equiv.symm_apply_apply]
    fin_cases i <;> rfl
  right_inv τ := by
    funext v
    simp

private theorem doubleCoord_zero_add_one_ne_zero (n : ℕ) [NeZero n] (x : ZMod n) :
    kitaevDoubleCoordinateEquiv n (x, 0) + 1 ≠ 0 := by
  intro hz
  rw [kitaevDoubleCoordinateEquiv_apply, Fin.val_zero, zero_add] at hz
  have hcast : ((2 * x.val : ℕ) : ZMod (n * 2)) + 1 = ((2 * x.val + 1 : ℕ) : ZMod (n * 2)) := by
    push_cast; rfl
  rw [hcast, ZMod.natCast_eq_zero_iff] at hz
  obtain ⟨k, hk⟩ := hz
  have hx := x.val_lt
  have h0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; omega
  have h1 : 1 ≤ k := Nat.pos_of_ne_zero h0
  have hle : n * 2 ≤ n * 2 * k := Nat.le_mul_of_pos_right _ h1
  omega

private theorem doubleCoord_one_add_one_eq_zero_iff (n : ℕ) [NeZero n] (x : ZMod n) :
    kitaevDoubleCoordinateEquiv n (x, 1) + 1 = 0 ↔ x + 1 = 0 := by
  rw [kitaevDoubleCoordinateEquiv_apply, Fin.val_one]
  have hcast : ((1 + 2 * x.val : ℕ) : ZMod (n * 2)) + 1 =
      ((2 * (x.val + 1) : ℕ) : ZMod (n * 2)) := by
    push_cast; ring
  have hxcast : x + 1 = ((x.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hcast, hxcast, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by linarith⟩

omit [DecidableEq G] [Fintype G] in
private theorem fineHorizClosure_tile (h : G) (v : TV) (i : Fin 4) :
    torusHorizontalClosureElement (width := width * 2) (height := height * 2) h
        (kitaevPeriodicTilingEquiv (v, i)) =
      match i with
      | 0 => torusHorizontalClosureElement h v
      | 1 => torusHorizontalClosureElement h v
      | 2 => 1
      | 3 => 1 := by
  fin_cases i <;>
    simp [torusHorizontalClosureElement, kitaevPeriodicTilingEquiv, kitaevCornerEquiv,
      doubleCoord_zero_add_one_ne_zero, doubleCoord_one_add_one_eq_zero_iff]

omit [DecidableEq G] [Fintype G] in
private theorem fineVertClosure_tile (g : G) (v : TV) (i : Fin 4) :
    torusVerticalClosureElement (width := width * 2) (height := height * 2) g
        (kitaevPeriodicTilingEquiv (v, i)) =
      match i with
      | 0 => torusVerticalClosureElement g v
      | 1 => 1
      | 2 => 1
      | 3 => torusVerticalClosureElement g v := by
  fin_cases i <;>
    simp [torusVerticalClosureElement, kitaevPeriodicTilingEquiv, kitaevCornerEquiv,
      doubleCoord_zero_add_one_ne_zero, doubleCoord_one_add_one_eq_zero_iff]

private def tiledBondEquiv :
    (((TV → G × G) × (TV → G × G)) × (TV → G × G × G × G)) ≃
      ((TV × Fin 4 → G) × (TV × Fin 4 → G)) where
  toFun p :=
    (fun q => ![(p.1.1 q.1).1, (p.1.1 q.1).2, (p.2 q.1).2.2.1, (p.2 q.1).1] q.2,
     fun q => ![(p.1.2 q.1).2, (p.2 q.1).2.1, (p.2 q.1).2.2.2, (p.1.2 q.1).1] q.2)
  invFun q :=
    ((fun v => (q.1 (v, 0), q.1 (v, 1)), fun v => (q.2 (v, 3), q.2 (v, 0))),
     fun v => (q.1 (v, 3), q.2 (v, 1), q.1 (v, 2), q.2 (v, 2)))
  left_inv p := by
    apply Prod.ext
    · apply Prod.ext <;> funext v <;> rfl
    · funext v; rfl
  right_inv q := by
    apply Prod.ext <;> funext ⟨v, i⟩ <;> fin_cases i <;> rfl

/-- Exact global fine-to-blocked contraction identity for arbitrary finite group
`G` and arbitrary closures `(g, h)`, derived by a bijection of all `2(2w)(2h)`
fine bonds with internal and doubled crossing bonds per block.
SCP10, arXiv:1001.3807v3, lines 2886–2911. -/
theorem quantumDoublePeriodicElementaryClosure_eq_blocked (g h : G) (σ : FV → G) :
    quantumDoublePeriodicElementaryClosure (width := width) (height := height) g h σ =
      quantumDoublePeriodicBlockedCoeff g h (quantumDoublePhysicalBlockingEquiv σ) := by
  unfold quantumDoublePeriodicElementaryClosure
  rw [show torusHorizontalClosure (width := width * 2) (height := height * 2)
        (rightRegularMatrix G) h =
      fun p => rightRegularMatrix G
        (torusHorizontalClosureElement (width := width * 2) (height := height * 2) h p) from
      funext fun p => torusHorizontalClosure_eq_map_element _ h p,
    show torusVerticalClosure (width := width * 2) (height := height * 2)
        (rightRegularMatrix G) g =
      fun p => rightRegularMatrix G
        (torusVerticalClosureElement (width := width * 2) (height := height * 2) g p) from
      funext fun p => torusVerticalClosure_eq_map_element _ g p]
  rw [torusBondNetwork_rightRegularMatrix]
  let E := kitaevPeriodicTilingEquiv (width := width) (height := height)
  let C : (TV × Fin 4 → G) ≃ (FV → G) := E.arrowCongr (Equiv.refl G)
  rw [← Fintype.sum_prod_type', ← (C.prodCongr C).sum_comp]
  rw [← (tiledBondEquiv (width := width) (height := height) (G := G)).sum_comp]
  simp only [Fintype.sum_prod_type]
  unfold quantumDoublePeriodicBlockedCoeff
  refine Finset.sum_congr rfl fun hb _ => Finset.sum_congr rfl fun vb _ => ?_
  have hprod (inner : TV → G × G × G × G) :
      (∏ p : FV, quantumDoublePeriodicElementarySite (width := width) (height := height) σ p
        (((C.prodCongr C) (tiledBondEquiv ((hb, vb), inner))).2 p,
         ((C.prodCongr C) (tiledBondEquiv ((hb, vb), inner))).1 p *
           torusHorizontalClosureElement (width := width * 2) (height := height * 2) h p,
         ((C.prodCongr C) (tiledBondEquiv ((hb, vb), inner))).2 (p.1, p.2 - 1) *
           torusVerticalClosureElement (width := width * 2) (height := height * 2) g
             (p.1, p.2 - 1),
         ((C.prodCongr C) (tiledBondEquiv ((hb, vb), inner))).1 (p.1 - 1, p.2))) =
      ∏ v : TV,
        let α := quantumDoublePeriodicBlockBoundary g h hb vb v
        let τ := quantumDoublePhysicalBlockingEquiv σ v
        let c := inner v
        quantumDoubleElementaryTensor α.1.2 c.1 α.2.1.1 c.2.1 τ.1 *
        quantumDoubleElementaryTensor α.2.1.2 c.2.1 α.2.2.1.1 c.2.2.1 τ.2.1 *
        quantumDoubleElementaryTensor α.2.2.1.2 c.2.2.1 α.2.2.2.1 c.2.2.2 τ.2.2.1 *
        quantumDoubleElementaryTensor α.2.2.2.2 c.2.2.2 α.1.1 c.1 τ.2.2.2 := by
    rw [← E.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Fin.prod_univ_four]
    have hdown (i : Fin 4) :
        ((E (v, i)).1, (E (v, i)).2 - 1) = E (kitaevTiledDown (v, i)) :=
      (kitaevPeriodicTilingEquiv_down (v, i)).symm
    have hleft (i : Fin 4) :
        ((E (v, i)).1 - 1, (E (v, i)).2) = E (kitaevTiledLeft (v, i)) :=
      (kitaevPeriodicTilingEquiv_left (v, i)).symm
    have hC1 (q : TV × Fin 4) :
        ((C.prodCongr C) (tiledBondEquiv ((hb, vb), inner))).1 (E q) =
          (tiledBondEquiv ((hb, vb), inner)).1 q := by
      simp [C, E]
    have hC2 (q : TV × Fin 4) :
        ((C.prodCongr C) (tiledBondEquiv ((hb, vb), inner))).2 (E q) =
          (tiledBondEquiv ((hb, vb), inner)).2 q := by
      simp [C, E]
    simp only [quantumDoublePeriodicElementarySite, quantumDoublePeriodicCorner,
      E, Equiv.symm_apply_apply, hdown, hleft, hC1, hC2, fineHorizClosure_tile]
    simp [quantumDoubleElementaryCorner, tiledBondEquiv, kitaevTiledDown, kitaevTiledLeft,
      fineVertClosure_tile, quantumDoublePeriodicBlockBoundary, quantumDoublePhysicalBlockingEquiv]
  simp_rw [hprod]
  unfold quantumDoubleElementaryBlock
  rw [Fintype.prod_sum]

/-- Explicit global virtual pair renormalization: changing every coarse doubled
bond `(a, b)` via `D⁻¹(c, d) = (c, c d⁻¹)` isolates all `2wh` surplus virtual
bond registers as `∏_v δ_{hd_v, 1} δ_{vd_v, 1}` with scalar prefactor `1`. -/
theorem quantumDoublePeriodicBlockedCoeff_renormBonds (g h : G)
    (τ : QuantumDoubleKLatticeConfig width height G) :
    quantumDoublePeriodicBlockedCoeff g h τ =
      ∑ hc : TV → G, ∑ vc : TV → G, ∑ hd : TV → G, ∑ vd : TV → G,
        (∏ v : TV, if hd v = 1 ∧ vd v = 1 then (1 : ℂ) else 0) *
          ∏ v : TV,
            if τ v =
              (hc v * torusHorizontalClosureElement h v * (vc v)⁻¹,
               vc (v.1, v.2 - 1) * torusVerticalClosureElement g (v.1, v.2 - 1) *
                 (hc v * torusHorizontalClosureElement h v)⁻¹,
               hc (v.1 - 1, v.2) *
                 (vc (v.1, v.2 - 1) * torusVerticalClosureElement g (v.1, v.2 - 1))⁻¹,
               vc v * (hc (v.1 - 1, v.2))⁻¹)
            then 1 else 0 := by
  let ePair : (TV → G) × (TV → G) ≃ (TV → G × G) :=
    { toFun := fun p v => quantumDoubleRenormPair.symm (p.1 v, p.2 v)
      invFun := fun f => (fun v => (quantumDoubleRenormPair (f v)).1,
        fun v => (quantumDoubleRenormPair (f v)).2)
      left_inv := fun p => Prod.ext (funext fun v => by simp) (funext fun v => by simp)
      right_inv := fun f => funext fun v => by simp }
  unfold quantumDoublePeriodicBlockedCoeff
  rw [← ePair.sum_comp]
  simp_rw [← ePair.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun hc _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun vc _ => Finset.sum_congr rfl fun hd _ =>
    Finset.sum_congr rfl fun vd _ => ?_
  simp_rw [quantumDoubleElementaryBlock_apply, Fintype.prod_boole]
  have hprod_mul :
      (if ∀ v : TV, hd v = 1 ∧ vd v = 1 then (1 : ℂ) else 0) *
        (if ∀ v : TV, τ v =
          (hc v * torusHorizontalClosureElement h v * (vc v)⁻¹,
           vc (v.1, v.2 - 1) * torusVerticalClosureElement g (v.1, v.2 - 1) *
             (hc v * torusHorizontalClosureElement h v)⁻¹,
           hc (v.1 - 1, v.2) *
             (vc (v.1, v.2 - 1) * torusVerticalClosureElement g (v.1, v.2 - 1))⁻¹,
           vc v * (hc (v.1 - 1, v.2))⁻¹) then (1 : ℂ) else 0) =
      if (∀ v : TV, hd v = 1 ∧ vd v = 1) ∧
        (∀ v : TV, τ v =
          (hc v * torusHorizontalClosureElement h v * (vc v)⁻¹,
           vc (v.1, v.2 - 1) * torusVerticalClosureElement g (v.1, v.2 - 1) *
             (hc v * torusHorizontalClosureElement h v)⁻¹,
           hc (v.1 - 1, v.2) *
             (vc (v.1, v.2 - 1) * torusVerticalClosureElement g (v.1, v.2 - 1))⁻¹,
           vc v * (hc (v.1 - 1, v.2))⁻¹)) then (1 : ℂ) else 0 := by
    split_ifs <;> simp_all
  rw [hprod_mul]
  congr 1
  apply propext
  have heP (c d : TV → G) (v : TV) : ePair (c, d) v = (c v, c v * (d v)⁻¹) := rfl
  constructor
  · intro hAll
    have hhd (v : TV) : hd v = 1 := by
      have h := (hAll v).1
      simp only [quantumDoubleRenormSurplus, quantumDoubleRenormColors,
        quantumDoublePeriodicBlockBoundary, heP, Prod.mk.injEq] at h
      have hE := h.2.1
      have h1 : hc v * (hd v)⁻¹ = hc v := mul_right_cancel hE
      exact inv_eq_one.mp (by simpa using h1)
    have hvd (v : TV) : vd v = 1 := by
      have h := (hAll v).1
      simp only [quantumDoubleRenormSurplus, quantumDoubleRenormColors,
        quantumDoublePeriodicBlockBoundary, heP, Prod.mk.injEq] at h
      exact inv_eq_one.mp (by simpa using h.1)
    refine ⟨fun v => ⟨hhd v, hvd v⟩, fun v => ?_⟩
    have h2 := (hAll v).2
    simpa [quantumDoublePeriodicBlockBoundary, heP, hhd, hvd] using h2
  · rintro ⟨h1, h2⟩ v
    have hhd (w : TV) : hd w = 1 := (h1 w).1
    have hvd (w : TV) : vd w = 1 := (h1 w).2
    refine ⟨?_, ?_⟩
    · simp [quantumDoubleRenormSurplus, quantumDoubleRenormColors,
        quantumDoublePeriodicBlockBoundary, heP, hhd, hvd]
    · simpa [quantumDoublePeriodicBlockBoundary, heP, hhd, hvd] using h2 v

omit [DecidableEq G] [Fintype G] in
/-- Global physical unitary bijection applying `quantumDoubleRenormPhysical` to
every `2 × 2` block of the fine torus, inverting original arrows and extracting
each block's clockwise holonomy into its fourth spin register. -/
def quantumDoubleGlobalRenormEquiv :
    (FV → G) ≃ QuantumDoubleKLatticeConfig width height G :=
  (quantumDoublePhysicalBlockingEquiv (width := width) (height := height)).trans
    (Equiv.piCongrRight fun _ => quantumDoubleRenormPhysical)

omit [DecidableEq G] [Fintype G] in
/-- Global physical unitary bijection regrouping `2 × 2` blocks and inverting
every individual fine spin `x ↦ x⁻¹`, turning original-arrow spins into the
clockwise `K`-tensor convention of SCP10 equation (7.10). -/
def quantumDoubleGlobalToKEquiv :
    (FV → G) ≃ QuantumDoubleKLatticeConfig width height G :=
  (quantumDoublePhysicalBlockingEquiv (width := width) (height := height)).trans
    (Equiv.piCongrRight fun _ =>
      (Equiv.inv G).prodCongr ((Equiv.inv G).prodCongr ((Equiv.inv G).prodCongr (Equiv.inv G))))

/-- Global physical RG matrix on the complete Hilbert space, from `(2w) × (2h)`
fine spins to coarse four-spin registers with explicit holonomy spins. -/
def quantumDoubleGlobalRenormMatrix :
    Matrix (QuantumDoubleKLatticeConfig width height G) (FV → G) ℂ :=
  endpointEmbeddingMatrix
    (quantumDoubleGlobalRenormEquiv (width := width) (height := height) (G := G)).toEmbedding

/-- Global physical unitary matrix sending fine elementary spins to coarse
clockwise `K`-tensor spins. -/
def quantumDoubleGlobalToKMatrix :
    Matrix (QuantumDoubleKLatticeConfig width height G) (FV → G) ℂ :=
  endpointEmbeddingMatrix
    (quantumDoubleGlobalToKEquiv (width := width) (height := height) (G := G)).toEmbedding

theorem quantumDoubleGlobalRenormMatrix_isIsometry :
    Matrix.IsIsometry
      (quantumDoubleGlobalRenormMatrix (width := width) (height := height) (G := G)) :=
  endpointEmbeddingMatrix_isIsometry _

theorem quantumDoubleGlobalRenormMatrix_conjTranspose_isIsometry :
    Matrix.IsIsometry
      (quantumDoubleGlobalRenormMatrix (width := width) (height := height) (G := G))ᴴ := by
  have h : (quantumDoubleGlobalRenormMatrix (width := width) (height := height) (G := G))ᴴ =
      endpointEmbeddingMatrix
        (quantumDoubleGlobalRenormEquiv (width := width) (height := height)
          (G := G)).symm.toEmbedding := by
    ext σ y
    simp [quantumDoubleGlobalRenormMatrix, endpointEmbeddingMatrix, Matrix.conjTranspose_apply,
      Equiv.eq_symm_apply, eq_comm]
  rw [h]
  exact endpointEmbeddingMatrix_isIsometry _

theorem quantumDoubleGlobalToKMatrix_isIsometry :
    Matrix.IsIsometry
      (quantumDoubleGlobalToKMatrix (width := width) (height := height) (G := G)) :=
  endpointEmbeddingMatrix_isIsometry _

theorem quantumDoubleGlobalToKMatrix_conjTranspose_isIsometry :
    Matrix.IsIsometry
      (quantumDoubleGlobalToKMatrix (width := width) (height := height) (G := G))ᴴ := by
  have h : (quantumDoubleGlobalToKMatrix (width := width) (height := height) (G := G))ᴴ =
      endpointEmbeddingMatrix
        (quantumDoubleGlobalToKEquiv (width := width) (height := height)
          (G := G)).symm.toEmbedding := by
    ext σ y
    simp [quantumDoubleGlobalToKMatrix, endpointEmbeddingMatrix, Matrix.conjTranspose_apply,
      Equiv.eq_symm_apply, eq_comm]
  rw [h]
  exact endpointEmbeddingMatrix_isIsometry _

private theorem endpointEmbedding_equiv_mulVec {α β : Type*} [Fintype α]
    [DecidableEq β] (e : α ≃ β) (ψ : α → ℂ) (y : β) :
    (endpointEmbeddingMatrix e.toEmbedding *ᵥ ψ) y = ψ (e.symm y) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (e.symm y)]
  · simp [endpointEmbeddingMatrix]
  · intro x _ hx
    have hne : y ≠ e x := fun h => hx (e.symm_apply_eq.mpr h).symm
    simp [endpointEmbeddingMatrix, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Global torus `T`-to-`R ⊗ |1⟩` physical renormalization:**
for every finite group `G` (without commutativity) and every closure `(g, h)`,
applying the global physical unitary `quantumDoubleGlobalRenormMatrix` to the
fine `(2w) × (2h)` elementary checkerboard state separates every block's fourth
physical spin into `|1⟩` and contracts the retained three-spin reduced tensor `R`
across all coarse bonds with scalar factor `1`.
SCP10, arXiv:1001.3807v3, lines 2886–2916. -/
theorem quantumDoubleGlobalRenormMatrix_mulVec_elementaryClosure (g h : G)
    (y : QuantumDoubleKLatticeConfig width height G) :
    (quantumDoubleGlobalRenormMatrix *ᵥ
        quantumDoublePeriodicElementaryClosure (width := width) (height := height) g h) y =
      (∏ v : TV, if (y v).2.2.2 = 1 then (1 : ℂ) else 0) *
        torusBondNetwork
          (fun v c => quantumDoubleRenormReducedTensor
            ((y v).1, (y v).2.1, (y v).2.2.1) c)
          (torusHorizontalClosure (rightRegularMatrix G) h)
          (torusVerticalClosure (rightRegularMatrix G) g) := by
  rw [quantumDoubleGlobalRenormMatrix, endpointEmbedding_equiv_mulVec,
    quantumDoublePeriodicElementaryClosure_eq_blocked,
    quantumDoublePeriodicBlockedCoeff_renormBonds]
  rw [show torusHorizontalClosure (width := width) (height := height) (rightRegularMatrix G) h =
      fun v => rightRegularMatrix G (torusHorizontalClosureElement h v) from
        funext fun v => torusHorizontalClosure_eq_map_element _ h v,
    show torusVerticalClosure (width := width) (height := height) (rightRegularMatrix G) g =
      fun v => rightRegularMatrix G (torusVerticalClosureElement g v) from
        funext fun v => torusVerticalClosure_eq_map_element _ g v]
  rw [torusBondNetwork_rightRegularMatrix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun hc _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun vc _ => ?_
  have hcollapse :
      (∑ hd : TV → G, ∑ vd : TV → G,
        (∏ v : TV, if hd v = 1 ∧ vd v = 1 then (1 : ℂ) else 0) *
          ∏ v : TV,
            if quantumDoublePhysicalBlockingEquiv (quantumDoubleGlobalRenormEquiv.symm y) v =
              (hc v * torusHorizontalClosureElement h v * (vc v)⁻¹,
               vc (v.1, v.2 - 1) * torusVerticalClosureElement g (v.1, v.2 - 1) *
                 (hc v * torusHorizontalClosureElement h v)⁻¹,
               hc (v.1 - 1, v.2) *
                 (vc (v.1, v.2 - 1) * torusVerticalClosureElement g (v.1, v.2 - 1))⁻¹,
               vc v * (hc (v.1 - 1, v.2))⁻¹) then (1 : ℂ) else 0) =
      ∏ v : TV,
        if quantumDoublePhysicalBlockingEquiv (quantumDoubleGlobalRenormEquiv.symm y) v =
          (hc v * torusHorizontalClosureElement h v * (vc v)⁻¹,
           vc (v.1, v.2 - 1) * torusVerticalClosureElement g (v.1, v.2 - 1) *
             (hc v * torusHorizontalClosureElement h v)⁻¹,
           hc (v.1 - 1, v.2) *
             (vc (v.1, v.2 - 1) * torusVerticalClosureElement g (v.1, v.2 - 1))⁻¹,
           vc v * (hc (v.1 - 1, v.2))⁻¹) then (1 : ℂ) else 0 := by
    rw [Finset.sum_eq_single (1 : TV → G)]
    · rw [Finset.sum_eq_single (1 : TV → G)]
      · simp
      · intro vd _ hvd
        have hex : ∃ v, vd v ≠ 1 := by
          by_contra hall; push Not at hall; exact hvd (funext hall)
        obtain ⟨v, hv⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro hd _ hhd
      apply Finset.sum_eq_zero
      intro vd _
      have hex : ∃ v, hd v ≠ 1 := by
        by_contra hall; push Not at hall; exact hhd (funext hall)
      obtain ⟨v, hv⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcollapse, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have harg : quantumDoublePhysicalBlockingEquiv (quantumDoubleGlobalRenormEquiv.symm y) v =
      quantumDoubleRenormPhysical.symm (y v) := by
    simp [quantumDoubleGlobalRenormEquiv]
  have hP (p q r s : G) :
      quantumDoubleRenormPhysical (q * p⁻¹, r * q⁻¹, s * r⁻¹, p * s⁻¹) =
        ((quantumDoubleRenormReducedSpins (p, q, r, s)).1,
         (quantumDoubleRenormReducedSpins (p, q, r, s)).2.1,
         (quantumDoubleRenormReducedSpins (p, q, r, s)).2.2, 1) := by
    simp [quantumDoubleRenormPhysical, quantumDoubleRenormReducedSpins, mul_assoc]
  simp only [harg, Equiv.symm_apply_eq, hP, quantumDoubleRenormReducedTensor, Prod.ext_iff]
  split_ifs <;> simp_all [Prod.ext_iff]

/-- **Normalized global torus `T`-to-`N ⊗ |1⟩` physical renormalization:**
rewriting the coarse contraction in terms of the exact coisometry
`N = |G|⁻¹/² R` (`quantumDoubleRenormNormalizedTensor`) extracts the exact
global scalar factor `(|G|^(1/2))^(w * h)`. -/
theorem quantumDoubleGlobalRenormMatrix_mulVec_elementaryClosure_normalized (g h : G)
    (y : QuantumDoubleKLatticeConfig width height G) :
    (quantumDoubleGlobalRenormMatrix *ᵥ
        quantumDoublePeriodicElementaryClosure (width := width) (height := height) g h) y =
      ((Real.sqrt (Fintype.card G) : ℂ) ^ (width * height)) *
        (∏ v : TV, if (y v).2.2.2 = 1 then (1 : ℂ) else 0) *
        torusBondNetwork
          (fun v c => quantumDoubleRenormNormalizedTensor
            ((y v).1, (y v).2.1, (y v).2.2.1) c)
          (torusHorizontalClosure (rightRegularMatrix G) h)
          (torusVerticalClosure (rightRegularMatrix G) g) := by
  rw [quantumDoubleGlobalRenormMatrix_mulVec_elementaryClosure]
  have hne : (Real.sqrt (Fintype.card G) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hcard : Fintype.card TV = width * height := by
    simp [TorusVertex, ZMod.card]
  have hnet :
      torusBondNetwork
          (fun v c => quantumDoubleRenormNormalizedTensor
            ((y v).1, (y v).2.1, (y v).2.2.1) c)
          (torusHorizontalClosure (rightRegularMatrix G) h)
          (torusVerticalClosure (rightRegularMatrix G) g) =
        ((Real.sqrt (Fintype.card G) : ℂ)⁻¹ ^ (width * height)) *
          torusBondNetwork
            (fun v c => quantumDoubleRenormReducedTensor
              ((y v).1, (y v).2.1, (y v).2.2.1) c)
            (torusHorizontalClosure (rightRegularMatrix G) h)
            (torusVerticalClosure (rightRegularMatrix G) g) := by
    unfold torusBondNetwork
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hprod :
        (∏ v : TV, quantumDoubleRenormNormalizedTensor ((y v).1, (y v).2.1, (y v).2.2.1)
          ((β v).2.2.2, (β v).1, (β (v.1, v.2 - 1)).2.2.1, (β (v.1 - 1, v.2)).2.1)) =
        ((Real.sqrt (Fintype.card G) : ℂ)⁻¹ ^ (width * height)) *
          ∏ v : TV, quantumDoubleRenormReducedTensor ((y v).1, (y v).2.1, (y v).2.2.1)
            ((β v).2.2.2, (β v).1, (β (v.1, v.2 - 1)).2.2.1, (β (v.1 - 1, v.2)).2.1) := by
      simp only [quantumDoubleRenormNormalizedTensor, Matrix.smul_apply, smul_eq_mul,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
    rw [hprod]
    ring
  rw [hnet]
  have hcancel :
      (Real.sqrt (Fintype.card G) : ℂ) ^ (width * height) *
        (Real.sqrt (Fintype.card G) : ℂ)⁻¹ ^ (width * height) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
  calc
    (∏ v : TV, if (y v).2.2.2 = 1 then (1 : ℂ) else 0) * _
        = ((Real.sqrt (Fintype.card G) : ℂ) ^ (width * height) *
            (Real.sqrt (Fintype.card G) : ℂ)⁻¹ ^ (width * height)) *
          ((∏ v : TV, if (y v).2.2.2 = 1 then (1 : ℂ) else 0) * _) := by
            rw [hcancel, one_mul]
    _ = _ := by ring

/-- **Global torus `T`-to-`K` unitary equivalence (all sectors):**
for every finite group `G` and every closure `(g, h)`, regrouping the `2 × 2`
fine spins and inverting each physical spin sends the fine `(2w) × (2h)`
elementary checkerboard state identically to `torusGClosure (rightRegularMatrix G)
(quantumDoubleKTensor G) g h`, with coefficient `1`.
SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2886–2923. -/
theorem quantumDoubleGlobalToKMatrix_mulVec_elementaryClosure (g h : G) :
    quantumDoubleGlobalToKMatrix *ᵥ
        quantumDoublePeriodicElementaryClosure (width := width) (height := height) g h =
      torusGClosure (width := width) (height := height)
        (rightRegularMatrix G) (quantumDoubleKTensor G) g h := by
  funext τ
  have hQ (x : G × G × G × G) :
      quantumDoubleRenormReconstruct (x.1, x.2.1, x.2.2.1, x.1 * x.2.1 * x.2.2.1 * x.2.2.2) =
        x := by
    rcases x with ⟨a, b, c, d⟩
    simp [quantumDoubleRenormReconstruct, mul_assoc]
  let y : QuantumDoubleKLatticeConfig width height G := fun v =>
    ((τ v).1, (τ v).2.1, (τ v).2.2.1, (τ v).1 * (τ v).2.1 * (τ v).2.2.1 * (τ v).2.2.2)
  have hsymm : quantumDoubleGlobalToKEquiv.symm τ =
      quantumDoubleGlobalRenormEquiv.symm y := by
    apply quantumDoublePhysicalBlockingEquiv.injective
    funext v
    have h1 : quantumDoublePhysicalBlockingEquiv (quantumDoubleGlobalToKEquiv.symm τ) v =
        ((τ v).1⁻¹, (τ v).2.1⁻¹, (τ v).2.2.1⁻¹, (τ v).2.2.2⁻¹) := by
      simp only [quantumDoubleGlobalToKEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
      rfl
    have h2 : quantumDoublePhysicalBlockingEquiv (quantumDoubleGlobalRenormEquiv.symm y) v =
        quantumDoubleRenormPhysical.symm (y v) := by
      simp [quantumDoubleGlobalRenormEquiv]
    rw [h1, h2]
    simp only [quantumDoubleRenormPhysical, Equiv.coe_fn_symm_mk, y, Prod.mk.injEq,
      true_and]
    group
  have hstep := quantumDoubleGlobalRenormMatrix_mulVec_elementaryClosure
    (width := width) (height := height) g h y
  rw [quantumDoubleGlobalRenormMatrix, endpointEmbedding_equiv_mulVec] at hstep
  rw [quantumDoubleGlobalToKMatrix, endpointEmbedding_equiv_mulVec, hsymm, hstep]
  unfold torusGClosure
  rw [show torusHorizontalClosure (width := width) (height := height) (rightRegularMatrix G) h =
      fun v => rightRegularMatrix G (torusHorizontalClosureElement h v) from
        funext fun v => torusHorizontalClosure_eq_map_element _ h v,
    show torusVerticalClosure (width := width) (height := height) (rightRegularMatrix G) g =
      fun v => rightRegularMatrix G (torusVerticalClosureElement g v) from
        funext fun v => torusVerticalClosure_eq_map_element _ g v]
  rw [torusBondNetwork_rightRegularMatrix, torusBondNetwork_rightRegularMatrix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun hb _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun vb _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hr := quantumDoubleRenormReducedTensor_reconstruct
    (vb v, hb v * torusHorizontalClosureElement h v,
      vb (v.1, v.2 - 1) * torusVerticalClosureElement g (v.1, v.2 - 1), hb (v.1 - 1, v.2)) (y v)
  simpa only [y, hQ] using hr

/-- **Untwisted global torus `T`-to-`K` identity:**
the global physical unitary sends the untwisted fine `(2w) × (2h)` elementary
checkerboard PEPS identically to the untwisted coarse `K`-tensor PEPS.
SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2886–2916. -/
theorem quantumDoubleGlobalToKMatrix_mulVec_elementaryPEPS :
    quantumDoubleGlobalToKMatrix *ᵥ
        (fun σ : FV → G =>
          torusBondNetwork
            (quantumDoublePeriodicElementarySite (width := width) (height := height) σ) 1 1) =
      fun τ => torusBondNetwork
        (fun v c => quantumDoubleKTensor G c.1 c.2.1 c.2.2.1 c.2.2.2 (τ v)) 1 1 := by
  have h1 : (fun σ : FV → G =>
      torusBondNetwork
        (quantumDoublePeriodicElementarySite (width := width) (height := height) σ) 1 1) =
      quantumDoublePeriodicElementaryClosure (width := width) (height := height) (1 : G) 1 := by
    funext σ
    unfold quantumDoublePeriodicElementaryClosure
    congr 1 <;> funext p <;> simp [torusHorizontalClosure, torusVerticalClosure]
  have h2 : (fun τ => torusBondNetwork (width := width) (height := height)
      (fun v c => quantumDoubleKTensor G c.1 c.2.1 c.2.2.1 c.2.2.2 (τ v)) 1 1) =
      torusGClosure (width := width) (height := height)
        (rightRegularMatrix G) (quantumDoubleKTensor G) 1 1 := by
    funext τ
    unfold torusGClosure
    congr 1 <;> funext v <;> simp [torusHorizontalClosure, torusVerticalClosure]
  rw [h1, h2]
  exact quantumDoubleGlobalToKMatrix_mulVec_elementaryClosure 1 1

/-- For `3 ≤ w, h`, the globally renormalized fine elementary checkerboard
closures for commuting pairs `(g, h)` span the entire common kernel of the
full-lattice blocked quantum-double Hamiltonian. -/
theorem ker_quantumDoubleKHamiltonian_eq_span_renormalizedElementary
    [Fact (2 < width)] [Fact (2 < height)] :
    (Matrix.mulVecLin (quantumDoubleKHamiltonian G width height)).ker =
      Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} =>
        quantumDoubleGlobalToKMatrix (width := width) (height := height) (G := G) *ᵥ
          quantumDoublePeriodicElementaryClosure (width := width) (height := height)
            p.1.1 p.1.2)) := by
  simp_rw [quantumDoubleGlobalToKMatrix_mulVec_elementaryClosure]
  exact ker_quantumDoubleKHamiltonian_eq_span_commutingClosure

end FineElementary

end TNLean.PEPS

