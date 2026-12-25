/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import TNLean.PEPS.ParentHamiltonian.Reblocking.MultiplicityRegularTwoByTwoUnitary
public import TNLean.PEPS.Tensor.Torus.TorusLabelledOpenCoefficient
import QICLean.ManyBody.Sites.Placement.RegionPlacement
import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularMultigraphPhysicalBlocking
import QICLean.Algebra.Kronecker.PiKroneckerRange
import QICLean.Analysis.Real.ComplexSqrt

/-!
# Local commuting-projector ancilla Hamiltonian for `2 × 2` regular PEPS renormalization

For any finite group `G`, finite physical alphabet `P`, positive torus dimensions `width, height`,
and local surplus embedding `ι : (Fin 4 → G) ↪ (Fin 3 → P)`, the embedded ancilla Bell product
`Ω_anc = twoByTwoEmbeddedBellState ι` on `TorusVertex width height → Fin 3 → P` is the unique
ground state of a local, finite-range, commuting-projector Hamiltonian `H_anc^loc` built from:
1. One-site embedding penalties `S_v = 1 - E_v E_v†` on `{v}` (`v : TV`);
2. Two-site Bell penalties `T_e = E_{D_e} (1 - Π_Bell(e)) E_{D_e}†` on
   `D_e = {torusLabelledBondTail e, torusLabelledBondHead e}` (`e : TB`).

We prove that every term is an orthogonal projector, all terms pairwise commute, `H_anc^loc` is
positive semidefinite and frustration-free with `ker H_anc^loc = ℂ ∙ Ω_anc`, and `H_anc^loc`
obeys the uniform unit spectral-gap Loewner bound `1 - |Ω_anc⟩⟨Ω_anc| ≤ H_anc^loc`, independent
of `width`, `height`, `G`, and `P`.

Source: SCP10, arXiv:1001.3807, Observations 6.5–6.6 (`Papers/1001.3807/paper_v3.tex`,
lines 1865–1915); see `docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix InnerProductSpace ComplexOrder MatrixOrder
open TNLean.Network.DependentBondNetwork

namespace TNLean.PEPS

section CommutingProjectorHelpers

private theorem isStarProjection_one_matrix {α : Type*} [Fintype α] [DecidableEq α] :
    IsStarProjection (1 : Matrix α α ℂ) :=
  ⟨Matrix.one_mul 1, Matrix.conjTranspose_one⟩

private theorem isStarProjection_posSemidef {α : Type*} [Fintype α]
    {P : Matrix α α ℂ} (hP : IsStarProjection P) : P.PosSemidef := by
  classical exact Matrix.nonneg_iff_posSemidef.mp hP.nonneg

private theorem isStarProjection_mul_of_commute {α : Type*} [Fintype α]
    {P Q : Matrix α α ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hcomm : Commute P Q) : IsStarProjection (P * Q) := by
  refine ⟨?_, ?_⟩
  · change (P * Q) * (P * Q) = P * Q
    calc P * Q * (P * Q) = P * (Q * P) * Q := by simp only [Matrix.mul_assoc]
      _ = P * (P * Q) * Q := by rw [hcomm.symm.eq]
      _ = (P * P) * (Q * Q) := by simp only [Matrix.mul_assoc]
      _ = P * Q := by rw [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]
  · change (P * Q)ᴴ = P * Q
    rw [Matrix.conjTranspose_mul, show Qᴴ = Q from hQ.isSelfAdjoint,
      show Pᴴ = P from hP.isSelfAdjoint, hcomm.symm.eq]

private theorem commuting_projectors_list_gap {α ι : Type*} [Fintype α] [DecidableEq α]
    (P : ι → Matrix α α ℂ) (l : List ι)
    (hproj : ∀ i ∈ l, IsStarProjection (P i))
    (hcomm : ∀ i ∈ l, ∀ j ∈ l, Commute (P i) (P j)) :
    let Q := (l.map fun i ↦ (1 : Matrix α α ℂ) - P i).prod
    IsStarProjection Q ∧
      (∀ A, (∀ i ∈ l, Commute A (P i)) → Commute A Q) ∧
      (∀ i ∈ l, P i * Q = 0) ∧
      ((l.map P).sum - (1 - Q)).PosSemidef := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil]
    refine ⟨isStarProjection_one_matrix, fun _ _ ↦ Commute.one_right _, (fun _ h ↦ nomatch h), ?_⟩
    simpa using (Matrix.PosSemidef.zero (n := α) (R := ℂ))
  | cons a t ih =>
    have hpa : IsStarProjection (P a) := hproj a (by simp)
    have hpt : ∀ i ∈ t, IsStarProjection (P i) := fun i hi ↦ hproj i (by simp [hi])
    have hct : ∀ i ∈ t, ∀ j ∈ t, Commute (P i) (P j) :=
      fun i hi j hj ↦ hcomm i (by simp [hi]) j (by simp [hj])
    obtain ⟨hQt, hcommQt, hannQt, hgapQt⟩ := ih hpt hct
    set Qt := (t.map fun i ↦ (1 : Matrix α α ℂ) - P i).prod
    have hcaQt : Commute (P a) Qt := hcommQt (P a) fun i hi ↦ hcomm a (by simp) i (by simp [hi])
    have h1aQt : Commute (1 - P a) Qt := (Commute.one_left Qt).sub_left hcaQt
    have hQ : IsStarProjection ((1 - P a) * Qt) :=
      isStarProjection_mul_of_commute hpa.one_sub hQt h1aQt
    refine ⟨by simpa [Qt] using hQ, fun A hA ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons]
      exact ((Commute.one_right A).sub_right (hA a (by simp))).mul_right
        (hcommQt A fun i hi ↦ hA i (by simp [hi]))
    · simp only [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hi with rfl | hit
      · rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hpa.isIdempotentElem.eq,
          sub_self, Matrix.zero_mul]
      · have hcia : Commute (P i) (1 - P a) :=
          (Commute.one_right _).sub_right (hcomm i (by simp [hit]) a (by simp))
        rw [← Matrix.mul_assoc, hcia.eq, Matrix.mul_assoc, hannQt i hit, Matrix.mul_zero]
    · simp only [List.map_cons, List.sum_cons, List.prod_cons]
      have hid : P a + (t.map P).sum - (1 - (1 - P a) * Qt) =
          ((t.map P).sum - (1 - Qt)) + P a * (1 - Qt) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]; abel
      rw [hid]
      exact hgapQt.add (isStarProjection_posSemidef
        (isStarProjection_mul_of_commute hpa hQt.one_sub ((Commute.one_right _).sub_right hcaQt)))

private theorem place_isStarProjection {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {D : Finset V} {K : Matrix (ManyBody.RegionConfig X D) (ManyBody.RegionConfig X D) ℂ}
    (hK : IsStarProjection K) : IsStarProjection (ManyBody.place D K) :=
  ⟨by change ManyBody.place D K * ManyBody.place D K = ManyBody.place D K
      rw [← ManyBody.place_mul, hK.isIdempotentElem.eq],
   by change (ManyBody.place D K)ᴴ = ManyBody.place D K
      rw [← ManyBody.place_conjTranspose, show Kᴴ = K from hK.isSelfAdjoint]⟩

private theorem isometry_conj_isStarProjection {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] {E : Matrix β α ℂ} (hE : Eᴴ * E = 1)
    {P : Matrix α α ℂ} (hP : IsStarProjection P) : IsStarProjection (E * P * Eᴴ) :=
  ⟨by change (E * P * Eᴴ) * (E * P * Eᴴ) = E * P * Eᴴ
      calc E * P * Eᴴ * (E * P * Eᴴ) = E * P * (Eᴴ * E) * P * Eᴴ := by simp only [Matrix.mul_assoc]
        _ = E * (P * P) * Eᴴ := by rw [hE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = E * P * Eᴴ := by rw [hP.isIdempotentElem.eq],
   by change (E * P * Eᴴ)ᴴ = E * P * Eᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        show Pᴴ = P from hP.isSelfAdjoint, Matrix.mul_assoc]⟩

private theorem posSemidef_sum {α ι : Type*} {s : Finset ι}
    {f : ι → Matrix α α ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end CommutingProjectorHelpers

/-! ### Local commuting-projector ancilla Hamiltonian on `TorusVertex width height` -/

section LocalAncillaHamiltonian

variable {width height : ℕ} [NeZero width] [NeZero height]
variable {G P : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P]

local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height
local notation "tT" => torusLabelledBondTail (width := width) (height := height)
local notation "tH" => torusLabelledBondHead (width := width) (height := height)
local notation "VL" => LocalConfig tT tH (fun _ ↦ Unit → G)
local notation "AX" => fun _ : TV ↦ Fin 3 → P
local notation "Ωanc" => twoByTwoEmbeddedBellState (width := width) (height := height)

/-- Identification of the four surplus half-edge labels at `v` with `Fin 4 → G`. SCP10, Obs. 6.6. -/
def torusSurplusFinFourEquiv (v : TV) : LocalConfig tT tH (fun _ ↦ Unit → G) v ≃ (Fin 4 → G) :=
  ((torusLocalTupleEquiv v).trans (finFourArrowEquiv (Unit → G)).symm).trans
    ((Equiv.refl (Fin 4)).arrowCongr (Equiv.funUnique Unit G))

/-- Vertex-local isometric embedding from surplus registers into `Fin 3 → P`. SCP10, Obs. 6.6. -/
def twoByTwoAncillaEmbedMatrix (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (v : TV) :
    Matrix (Fin 3 → P) (LocalConfig tT tH (fun _ ↦ Unit → G) v) ℂ :=
  Matrix.of fun r τ ↦ if r = ι (torusSurplusFinFourEquiv v τ) then 1 else 0

/-- Region-local isometric embedding `⨂_{v ∈ D} E_v` from virtual surplus registers on `D` into
ancilla spins on `D`. Source: SCP10, Observation 6.6. -/
def twoByTwoRegionAncillaEmbed (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (D : Finset TV) :
    Matrix (ManyBody.RegionConfig AX D) (ManyBody.RegionConfig VL D) ℂ :=
  Matrix.piKronecker fun v : D ↦ twoByTwoAncillaEmbedMatrix (width := width) (height := height) ι v

omit [Group G] [Fintype G] in
private theorem ancillaEmbed_conjTranspose_mul (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (v : TV) :
    (twoByTwoAncillaEmbedMatrix (width := width) (height := height) ι v)ᴴ *
      twoByTwoAncillaEmbedMatrix (width := width) (height := height) ι v = 1 := by
  classical
  ext τ₁ τ₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, twoByTwoAncillaEmbedMatrix,
    Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (ι (torusSurplusFinFourEquiv v τ₁))]
  · simp [ι.injective.eq_iff, (torusSurplusFinFourEquiv v).injective.eq_iff]
  · exact fun r _ hr ↦ by simp [hr]
  · simp only [Finset.mem_univ, not_true_eq_false, ↓reduceIte, star_one,
      EmbeddingLike.apply_eq_iff_eq, mul_ite, mul_one, mul_zero, ite_eq_right_iff, one_ne_zero,
      imp_false, IsEmpty.forall_iff]

omit [Group G] [Fintype G] in
private theorem regionAncillaEmbed_conjTranspose_mul (ι : (Fin 4 → G) ↪ (Fin 3 → P))
    (D : Finset TV) :
    (twoByTwoRegionAncillaEmbed (width := width) (height := height) ι D)ᴴ *
      twoByTwoRegionAncillaEmbed (width := width) (height := height) ι D = 1 := by
  classical
  rw [twoByTwoRegionAncillaEmbed, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  simp [ancillaEmbed_conjTranspose_mul, Matrix.piKronecker_one]

/-- Support region of each term in `twoByTwoLocalAncillaInteraction`: `{v}` for vertex embedding
penalties and `{tail e, head e}` for bond Bell penalties. Source: SCP10, Obs. 6.5–6.6. -/
def twoByTwoLocalAncillaSupport : TV ⊕ TB → Finset TV
  | Sum.inl v => {v}
  | Sum.inr e => {tT e, tH e}

omit [NeZero width] [NeZero height] in
/-- Every support of `twoByTwoLocalAncillaSupport` has cardinality at most `2`. -/
theorem card_twoByTwoLocalAncillaSupport_le_two (i : TV ⊕ TB) :
    (twoByTwoLocalAncillaSupport (width := width) (height := height) i).card ≤ 2 := by
  cases i with
  | inl v => simp [twoByTwoLocalAncillaSupport]
  | inr e => exact (Finset.card_insert_le _ _).trans (by simp)

/-- Local virtual Bell projector on the two endpoints of coarse bond `e`, acting as identity on all
other half-edges incident to `{tail e, head e}`. Source: SCP10, Observation 6.5. -/
def twoByTwoBondBellProjector (e : TB) :
    Matrix (ManyBody.RegionConfig VL ({tT e, tH e} : Finset TV))
      (ManyBody.RegionConfig VL ({tT e, tH e} : Finset TV)) ℂ :=
  Matrix.of fun τ₁ τ₂ ↦
    if (∀ (v : ({tT e, tH e} : Finset TV)) (p : IncidentEndpoint tT tH v.val),
          p.val.1 ≠ e → τ₁ v p = τ₂ v p) ∧
        τ₁ ⟨tT e, by simp⟩ ⟨(e, false), rfl⟩ () = τ₁ ⟨tH e, by simp⟩ ⟨(e, true), rfl⟩ () ∧
        τ₂ ⟨tT e, by simp⟩ ⟨(e, false), rfl⟩ () = τ₂ ⟨tH e, by simp⟩ ⟨(e, true), rfl⟩ ()
    then (Fintype.card G : ℂ)⁻¹ else 0

private def singleBondBellProjector :
    Matrix ((Unit → G) × (Unit → G)) ((Unit → G) × (Unit → G)) ℂ :=
  Matrix.of fun a b ↦
    if a.1 () = a.2 () ∧ b.1 () = b.2 () then (Fintype.card G : ℂ)⁻¹ else 0

private def pairToSiteEquiv :
    ((e : TB) → (Unit → G) × (Unit → G)) ≃ ((v : TV) → VL v) :=
  (endpointPairEquiv (fun _ : TB ↦ Unit → G)).symm.trans
    (endpointSiteEquiv tT tH (fun _ ↦ Unit → G))

omit [Group G] in
private theorem place_bondBellProjector_eq_reindex (e : TB) :
    ManyBody.place (X := VL) ({tT e, tH e} : Finset TV)
        (twoByTwoBondBellProjector (width := width) (height := height) (G := G) e) =
      Matrix.reindex (pairToSiteEquiv (width := width) (height := height) (G := G))
        (pairToSiteEquiv (width := width) (height := height) (G := G))
        (ManyBody.place (X := fun _ : TB ↦ (Unit → G) × (Unit → G)) {e}
          (Matrix.reindex (Equiv.funUnique ({e} : Finset TB) _).symm
            (Equiv.funUnique ({e} : Finset TB) _).symm
            (singleBondBellProjector (G := G)))) := by
  classical
  ext η₁ η₂
  rw [ManyBody.place_apply, Matrix.reindex_apply, Matrix.submatrix_apply, ManyBody.place_apply]
  let φ := pairToSiteEquiv (width := width) (height := height) (G := G)
  have hL : (∀ v ∉ ({tT e, tH e} : Finset TV), η₁ v = η₂ v) ∧
      (∀ (v : ({tT e, tH e} : Finset TV)) (p : IncidentEndpoint tT tH v.val),
        p.val.1 ≠ e → η₁ v.val p = η₂ v.val p) ↔
      (∀ e' ∉ ({e} : Finset TB), φ.symm η₁ e' = φ.symm η₂ e') := by
    constructor
    · rintro ⟨hout, hin⟩ e' he'
      have hne : e' ≠ e := by simpa using he'
      have hpt (b : Bool) : η₁ (endpointVertex tT tH (e', b)) ⟨(e', b), rfl⟩ =
          η₂ (endpointVertex tT tH (e', b)) ⟨(e', b), rfl⟩ := by
        by_cases hv : endpointVertex tT tH (e', b) ∈ ({tT e, tH e} : Finset TV)
        · exact hin ⟨_, hv⟩ ⟨(e', b), rfl⟩ hne
        · exact congrFun (hout _ hv) ⟨(e', b), rfl⟩
      exact Prod.ext (hpt true) (hpt false)
    · intro hpair
      have hpt (v : TV) (p : IncidentEndpoint tT tH v) (hne : p.val.1 ≠ e) :
          η₁ v p = η₂ v p := by
        rcases p with ⟨⟨e', b⟩, hv⟩; subst hv
        have heq := hpair e' (by simpa using hne)
        cases b
        · exact congrArg Prod.snd heq
        · exact congrArg Prod.fst heq
      refine ⟨fun v hv ↦ funext fun p ↦ hpt v p fun he ↦ hv ?_, fun v p hne ↦ hpt v.val p hne⟩
      rcases p with ⟨⟨e', b⟩, rfl⟩; subst he; cases b <;> simp [endpointVertex]
  have h1 : φ.symm η₁ e = (η₁ (tH e) ⟨(e, true), rfl⟩, η₁ (tT e) ⟨(e, false), rfl⟩) := rfl
  have h2 : φ.symm η₂ e = (η₂ (tH e) ⟨(e, true), rfl⟩, η₂ (tT e) ⟨(e, false), rfl⟩) := rfl
  by_cases h1out : ∀ v ∉ ({tT e, tH e} : Finset TV), η₁ v = η₂ v
  · by_cases hr : ∀ e' ∉ ({e} : Finset TB), φ.symm η₁ e' = φ.symm η₂ e'
    · have h1in := (hL.mpr hr).2
      trans twoByTwoBondBellProjector (G := G) e (fun v ↦ η₁ v.val) (fun v ↦ η₂ v.val)
      · exact ite_eq_left_iff.mpr fun h ↦ absurd h1out h
      · trans singleBondBellProjector (G := G) (φ.symm η₁ e) (φ.symm η₂ e)
        · dsimp only [twoByTwoBondBellProjector, singleBondBellProjector, Matrix.of_apply]
          exact if_congr
            ⟨fun ⟨_, a, b⟩ ↦ ⟨by rw [h1]; exact a.symm, by rw [h2]; exact b.symm⟩,
             fun ⟨a, b⟩ ↦ ⟨h1in, by rw [h1] at a; exact a.symm, by rw [h2] at b; exact b.symm⟩⟩
            rfl rfl
        · exact (ite_eq_left_iff.mpr fun h ↦ absurd hr h).symm
    · have h1in : ¬ ∀ (v : ({tT e, tH e} : Finset TV)) (p : IncidentEndpoint tT tH v.val),
          p.val.1 ≠ e → η₁ v.val p = η₂ v.val p := fun hi ↦ hr (hL.mp ⟨h1out, hi⟩)
      trans twoByTwoBondBellProjector (G := G) e (fun v ↦ η₁ v.val) (fun v ↦ η₂ v.val)
      · exact ite_eq_left_iff.mpr fun h ↦ absurd h1out h
      · trans (0 : ℂ)
        · dsimp only [twoByTwoBondBellProjector, Matrix.of_apply]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 h1in
        · exact (ite_eq_right_iff.mpr fun h ↦ absurd h hr).symm
  · have hr : ¬ ∀ e' ∉ ({e} : Finset TB), φ.symm η₁ e' = φ.symm η₂ e' :=
      fun h ↦ h1out (hL.mpr h).1
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h h1out).trans
      (ite_eq_right_iff.mpr fun h ↦ absurd h hr).symm

private theorem isStarProjection_singleBondBellProjector :
    IsStarProjection (singleBondBellProjector (G := G)) := by
  classical
  refine ⟨?_, ?_⟩
  · change singleBondBellProjector (G := G) * singleBondBellProjector (G := G) =
      singleBondBellProjector (G := G)
    ext a b; rw [Matrix.mul_apply]; simp only [singleBondBellProjector, Matrix.of_apply]
    by_cases hab : a.1 () = a.2 () ∧ b.1 () = b.2 ()
    · simp only [hab, ↓reduceIte, true_and, and_true]
      let diag : G → (Unit → G) × (Unit → G) := fun g ↦ (fun _ ↦ g, fun _ ↦ g)
      have hsum : (∑ c : (Unit → G) × (Unit → G),
          (if c.1 () = c.2 () then (Fintype.card G : ℂ)⁻¹ else 0) *
            (if c.1 () = c.2 () then (Fintype.card G : ℂ)⁻¹ else 0)) =
          (Fintype.card G : ℂ)⁻¹ := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image diag) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun g₁ _ g₂ _ h ↦ congrFun (congrArg Prod.fst h) ())]
          simp only [diag, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
        · intro c _ hc
          have hne : c.1 () ≠ c.2 () := fun h ↦ hc <| Finset.mem_image.mpr
            ⟨c.1 (), Finset.mem_univ _, Prod.ext (funext fun () ↦ rfl) (funext fun () ↦ h)⟩
          simp [hne]
      simpa only [mul_ite, mul_zero, ite_mul, zero_mul] using hsum
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases h1 : a.1 () = a.2 ()
      · have h2 : b.1 () ≠ b.2 () := fun hb ↦ hab ⟨h1, hb⟩
        simp [h2]
      · simp [h1]
  · change (singleBondBellProjector (G := G))ᴴ = singleBondBellProjector (G := G)
    ext a b
    simp only [Matrix.conjTranspose_apply, singleBondBellProjector, Matrix.of_apply,
      apply_ite star, star_zero, star_inv₀, star_natCast, and_comm]

private theorem isStarProjection_place_bondBellProjector (e : TB) :
    IsStarProjection (ManyBody.place (X := VL) ({tT e, tH e} : Finset TV)
      (twoByTwoBondBellProjector (width := width) (height := height) (G := G) e)) := by
  classical
  rw [place_bondBellProjector_eq_reindex]
  have hinner : IsStarProjection (ManyBody.place (X := fun _ : TB ↦ (Unit → G) × (Unit → G)) {e}
      (Matrix.reindex (Equiv.funUnique ({e} : Finset TB) _).symm
        (Equiv.funUnique ({e} : Finset TB) _).symm (singleBondBellProjector (G := G)))) := by
    refine place_isStarProjection ⟨?_, ?_⟩
    · change Matrix.reindex _ _ _ * Matrix.reindex _ _ _ = _
      rw [← Matrix.reindex_mul, isStarProjection_singleBondBellProjector.isIdempotentElem.eq]
    · change (Matrix.reindex _ _ _)ᴴ = _
      rw [Matrix.conjTranspose_reindex,
        show (singleBondBellProjector (G := G))ᴴ = _ from
          isStarProjection_singleBondBellProjector.isSelfAdjoint]
  exact ⟨by change Matrix.reindex _ _ _ * Matrix.reindex _ _ _ = _
            rw [← Matrix.reindex_mul, hinner.isIdempotentElem.eq],
         by change (Matrix.reindex _ _ _)ᴴ = _
            rw [Matrix.conjTranspose_reindex, show _ᴴ = _ from hinner.isSelfAdjoint]⟩

private theorem isStarProjection_bondBellProjector (e : TB) :
    IsStarProjection
      (twoByTwoBondBellProjector (width := width) (height := height) (G := G) e) := by
  classical
  have : ∀ v : TV, Nonempty (VL v) := fun _ ↦ ⟨fun _ _ ↦ 1⟩
  have hp := isStarProjection_place_bondBellProjector (width := width) (height := height) (G := G) e
  have hinj := ManyBody.place_injective (X := VL) (D := ({tT e, tH e} : Finset TV))
  refine ⟨hinj ?_, hinj ?_⟩
  · change ManyBody.place _ (_ * _) = _
    rw [ManyBody.place_mul]; exact hp.isIdempotentElem.eq
  · change ManyBody.place _ _ᴴ = _
    rw [ManyBody.place_conjTranspose]; exact hp.isSelfAdjoint

omit [Group G] in
private theorem place_singleBondBell_eq_piKronecker (e : TB) :
    ManyBody.place (X := fun _ : TB ↦ (Unit → G) × (Unit → G)) {e}
        (Matrix.reindex (Equiv.funUnique ({e} : Finset TB) _).symm
          (Equiv.funUnique ({e} : Finset TB) _).symm (singleBondBellProjector (G := G))) =
      Matrix.piKronecker fun e' : TB ↦
        if e' = e then singleBondBellProjector (G := G) else 1 := by
  classical
  rw [ManyBody.piKronecker_eq_place (D := {e}) _ fun e' he' ↦ by
    simp [show e' ≠ e by simpa using he']]
  refine congrArg (ManyBody.place _) ?_
  ext x y; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.piKronecker_apply]

omit [Group G] in
private theorem commute_place_bondBellProjector (e₁ e₂ : TB) :
    Commute
      (ManyBody.place (X := VL) ({tT e₁, tH e₁} : Finset TV)
        (twoByTwoBondBellProjector (width := width) (height := height) (G := G) e₁))
      (ManyBody.place (X := VL) ({tT e₂, tH e₂} : Finset TV)
        (twoByTwoBondBellProjector (width := width) (height := height) (G := G) e₂)) := by
  classical
  rw [place_bondBellProjector_eq_reindex, place_bondBellProjector_eq_reindex,
    place_singleBondBell_eq_piKronecker, place_singleBondBell_eq_piKronecker]
  change Matrix.reindex _ _ _ * Matrix.reindex _ _ _ = Matrix.reindex _ _ _ * Matrix.reindex _ _ _
  rw [← Matrix.reindex_mul, ← Matrix.reindex_mul, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  refine congrArg (fun K ↦ Matrix.reindex _ _ (Matrix.piKronecker K)) (funext fun e' ↦ ?_)
  by_cases h1 : e' = e₁ <;> by_cases h2 : e' = e₂ <;> simp [h1, h2]

/-- Local term of `twoByTwoLocalAncillaInteraction ι`: 1-site embedding penalty `1 - E_v E_v†` on
`{v}` or 2-site Bell penalty `E_{D_e} (1 - Π_Bell(e)) E_{D_e}†` on `D_e = {tail e, head e}`.
Source: SCP10, Observations 6.5–6.6. -/
def twoByTwoLocalAncillaTerm (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    (i : TV ⊕ TB) → Matrix (ManyBody.RegionConfig AX (twoByTwoLocalAncillaSupport i))
      (ManyBody.RegionConfig AX (twoByTwoLocalAncillaSupport i)) ℂ
  | Sum.inl v =>
      1 - twoByTwoRegionAncillaEmbed (width := width) (height := height) ι {v} *
        (twoByTwoRegionAncillaEmbed (width := width) (height := height) ι {v})ᴴ
  | Sum.inr e =>
      twoByTwoRegionAncillaEmbed (width := width) (height := height) ι {tT e, tH e} *
        (1 - twoByTwoBondBellProjector (width := width) (height := height) (G := G) e) *
        (twoByTwoRegionAncillaEmbed (width := width) (height := height) ι {tT e, tH e})ᴴ

/-- Local commuting-projector ancilla interaction on `TorusVertex width height` with supports of
cardinality at most `2`. Source: SCP10, Observations 6.5–6.6. -/
def twoByTwoLocalAncillaInteraction (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    ManyBody.Interaction AX (twoByTwoLocalAncillaSupport (width := width) (height := height)) :=
  ManyBody.Interaction.ofPlace twoByTwoLocalAncillaSupport (twoByTwoLocalAncillaTerm ι)

/-- Local commuting-projector ancilla Hamiltonian `H_anc^loc = ∑_v S_v + ∑_e T_e` on ancilla spins
`TV → Fin 3 → P`. Source: SCP10, Observations 6.5–6.6. -/
def twoByTwoLocalAncillaHamiltonian (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    Matrix (TV → Fin 3 → P) (TV → Fin 3 → P) ℂ :=
  (twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).hamiltonian

/-- Global rank-1 complement ancilla projector `1 - |Ω_anc⟩⟨Ω_anc|`. Source: SCP10, Obs. 6.6. -/
def twoByTwoGlobalAncillaProjector (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    Matrix (TV → Fin 3 → P) (TV → Fin 3 → P) ℂ :=
  1 - Matrix.vecMulVec (Ωanc ι).ofLp (star (Ωanc ι).ofLp)

omit [Group G] in
private theorem localAncilla_term_inl (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (v : TV) :
    (twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term (Sum.inl v) =
      ManyBody.place (X := AX) {v}
        (1 - twoByTwoRegionAncillaEmbed (width := width) (height := height) ι {v} *
          (twoByTwoRegionAncillaEmbed (width := width) (height := height) ι {v})ᴴ) := rfl

omit [Group G] in
private theorem localAncilla_term_inr (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (e : TB) :
    (twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term (Sum.inr e) =
      ManyBody.place (X := AX) {tT e, tH e}
        (twoByTwoRegionAncillaEmbed (width := width) (height := height) ι {tT e, tH e} *
          (1 - twoByTwoBondBellProjector (width := width) (height := height) (G := G) e) *
          (twoByTwoRegionAncillaEmbed (width := width) (height := height) ι {tT e, tH e})ᴴ) := rfl

/-- Every term of `twoByTwoLocalAncillaInteraction ι` is an orthogonal projector. SCP10, 6.5–6.6. -/
theorem isStarProjection_twoByTwoLocalAncillaInteraction_term
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (i : TV ⊕ TB) :
    IsStarProjection
      ((twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term i) := by
  classical
  cases i with
  | inl v =>
    rw [localAncilla_term_inl]
    refine place_isStarProjection (IsStarProjection.one_sub ?_)
    have h1 := isometry_conj_isStarProjection
      (regionAncillaEmbed_conjTranspose_mul (width := width) (height := height) ι {v})
      isStarProjection_one_matrix
    simpa only [Matrix.mul_one] using h1
  | inr e =>
    rw [localAncilla_term_inr]
    exact place_isStarProjection (isometry_conj_isStarProjection
      (regionAncillaEmbed_conjTranspose_mul (width := width) (height := height) ι {tT e, tH e})
      (isStarProjection_bondBellProjector (width := width) (height := height) (G := G) e).one_sub)

omit [Group G] in
private theorem one_sub_term_inl_eq_piKronecker
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (v : TV) :
    (1 : Matrix (TV → Fin 3 → P) (TV → Fin 3 → P) ℂ) -
        (twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term (Sum.inl v) =
      Matrix.piKronecker fun u : TV ↦
        if u = v then
          twoByTwoAncillaEmbedMatrix (width := width) (height := height) ι u *
            (twoByTwoAncillaEmbedMatrix (width := width) (height := height) ι u)ᴴ
        else 1 := by
  rw [localAncilla_term_inl, ManyBody.place_sub, ManyBody.place_one, sub_sub_cancel,
    ManyBody.piKronecker_eq_place (D := {v}) _ fun u hu ↦ by simp [show u ≠ v by simpa using hu]]
  refine congrArg (ManyBody.place (X := AX) {v}) ?_
  rw [twoByTwoRegionAncillaEmbed, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  refine congrArg Matrix.piKronecker (funext fun u ↦ ?_)
  simp [Finset.mem_singleton.mp u.property]

/-- All terms of `twoByTwoLocalAncillaInteraction ι` pairwise commute. Source: SCP10, 6.5–6.6. -/
theorem commute_twoByTwoLocalAncillaInteraction_term
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (i j : TV ⊕ TB) :
    Commute ((twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term i)
      ((twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term j) := by
  let E := twoByTwoAncillaEmbedMatrix (width := width) (height := height) ι
  let J (v : TV) := E v * (E v)ᴴ
  have hJ_mul_E (v : TV) : J v * E v = E v := by
    rw [Matrix.mul_assoc, ancillaEmbed_conjTranspose_mul ι v, Matrix.mul_one]
  have hJ_idem (v : TV) : J v * J v = J v := by
    rw [← Matrix.mul_assoc, hJ_mul_E]
  have hJ_herm (v : TV) : (J v)ᴴ = J v := by
    simp only [J, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hJ0 (v : TV) : J v ≠ 0 := fun h0 ↦ by
    have h1 : (E v)ᴴ * J v * E v = 1 := by
      rw [Matrix.mul_assoc, hJ_mul_E, ancillaEmbed_conjTranspose_mul ι v]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h1
    have h00 := congrFun (congrFun h1 (fun _ _ ↦ 1)) (fun _ _ ↦ 1)
    rw [Matrix.zero_apply, Matrix.one_apply_eq] at h00; exact zero_ne_one h00
  let mask (S : Finset TV) : Matrix (TV → Fin 3 → P) (TV → Fin 3 → P) ℂ :=
    Matrix.piKronecker fun u : TV ↦ if u ∈ S then J u else 1
  have hmask_mul (R S : Finset TV) : mask R * mask S = mask (R ∪ S) := by
    dsimp only [mask]; rw [Matrix.piKronecker_mul]
    refine congrArg Matrix.piKronecker (funext fun u ↦ ?_)
    by_cases hR : u ∈ R <;> by_cases hS : u ∈ S <;> simp [hR, hS, hJ_idem]
  have hmask_place (R : Finset TV) :
      mask R = ManyBody.place (X := AX) R (Matrix.piKronecker fun w : R ↦ J w.val) := by
    dsimp only [mask]; rw [ManyBody.piKronecker_eq_place (D := R) _ fun u hu ↦ by simp [hu]]
    refine congrArg (ManyBody.place _ <| Matrix.piKronecker ·) (funext fun w ↦ ?_)
    simp [w.property]
  have hmask_comm_T (e : TB) (S : Finset TV) :
      Commute ((twoByTwoLocalAncillaInteraction ι).term (Sum.inr e)) (mask S) := by
    let De : Finset TV := {tT e, tH e}
    let A := twoByTwoRegionAncillaEmbed ι De * (1 - twoByTwoBondBellProjector (G := G) e) *
      (twoByTwoRegionAncillaEmbed ι De)ᴴ
    have hL : Matrix.piKronecker (fun w : De ↦ if w.val ∈ S then J w.val else 1) * A = A := by
      have h1 : Matrix.piKronecker (fun w : De ↦ if w.val ∈ S then J w.val else 1) *
          twoByTwoRegionAncillaEmbed ι De = twoByTwoRegionAncillaEmbed ι De := by
        rw [twoByTwoRegionAncillaEmbed, Matrix.piKronecker_mul]
        refine congrArg Matrix.piKronecker (funext fun w ↦ ?_)
        split_ifs
        · exact hJ_mul_E w.val
        · exact Matrix.one_mul _
      simp only [A, ← Matrix.mul_assoc, h1]
    have hR : A * Matrix.piKronecker (fun w : De ↦ if w.val ∈ S then J w.val else 1) = A := by
      have h1 : (twoByTwoRegionAncillaEmbed ι De)ᴴ *
          Matrix.piKronecker (fun w : De ↦ if w.val ∈ S then J w.val else 1) =
          (twoByTwoRegionAncillaEmbed ι De)ᴴ := by
        rw [twoByTwoRegionAncillaEmbed, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
        refine congrArg Matrix.piKronecker (funext fun w ↦ ?_)
        split_ifs
        · simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hJ_herm] using
            congrArg Matrix.conjTranspose (hJ_mul_E w.val)
        · simp
      simp only [A, Matrix.mul_assoc, h1]
    rw [localAncilla_term_inr]
    exact (ManyBody.piKronecker_mul_place (X := AX) (Y := AX)
      (fun u : TV ↦ if u ∈ S then J u else 1) (hL.trans hR.symm)).symm
  have hT_absorb (e : TB) :
      (twoByTwoLocalAncillaInteraction ι).term (Sum.inr e) * mask {tT e, tH e} =
        (twoByTwoLocalAncillaInteraction ι).term (Sum.inr e) := by
    rw [localAncilla_term_inr, hmask_place, ← ManyBody.place_mul]
    refine congrArg (ManyBody.place (X := AX) {tT e, tH e}) ?_
    have h1 : (twoByTwoRegionAncillaEmbed ι {tT e, tH e})ᴴ *
        Matrix.piKronecker (fun w : ({tT e, tH e} : Finset TV) ↦ J w.val) =
        (twoByTwoRegionAncillaEmbed ι {tT e, tH e})ᴴ := by
      rw [twoByTwoRegionAncillaEmbed, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
      refine congrArg Matrix.piKronecker (funext fun w ↦ ?_)
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hJ_herm] using
        congrArg Matrix.conjTranspose (hJ_mul_E w.val)
    rw [Matrix.mul_assoc, h1]
  have hST (v : TV) (e : TB) :
      Commute ((twoByTwoLocalAncillaInteraction ι).term (Sum.inl v))
        ((twoByTwoLocalAncillaInteraction ι).term (Sum.inr e)) := by
    have h1 : Commute ((twoByTwoLocalAncillaInteraction ι).term (Sum.inr e))
        (1 - (twoByTwoLocalAncillaInteraction ι).term (Sum.inl v)) := by
      rw [one_sub_term_inl_eq_piKronecker]
      simpa only [mask, Finset.mem_singleton] using hmask_comm_T e {v}
    have h2 := (Commute.one_right _).sub_right h1
    simpa [sub_sub_cancel] using h2.symm
  cases i with
  | inl u =>
    cases j with
    | inl v =>
      have h1 : Commute (1 - (twoByTwoLocalAncillaInteraction ι).term (Sum.inl u))
          (1 - (twoByTwoLocalAncillaInteraction ι).term (Sum.inl v)) := by
        rw [one_sub_term_inl_eq_piKronecker, one_sub_term_inl_eq_piKronecker]
        change Matrix.piKronecker _ * Matrix.piKronecker _ =
          Matrix.piKronecker _ * Matrix.piKronecker _
        rw [Matrix.piKronecker_mul, Matrix.piKronecker_mul]
        refine congrArg Matrix.piKronecker (funext fun w ↦ ?_)
        by_cases hu : w = u <;> by_cases hv : w = v <;> simp [hu, hv]
      have h2 := (Commute.one_left _).sub_left ((Commute.one_right _).sub_right h1)
      simpa [sub_sub_cancel] using h2
    | inr e => exact hST u e
  | inr e₁ =>
    cases j with
    | inl v => exact (hST v e₁).symm
    | inr e₂ =>
      let D₁ : Finset TV := {tT e₁, tH e₁}; let D₂ : Finset TV := {tT e₂, tH e₂}
      let T₁ := (twoByTwoLocalAncillaInteraction ι).term (Sum.inr e₁)
      let T₂ := (twoByTwoLocalAncillaInteraction ι).term (Sum.inr e₂)
      let K₁ := ManyBody.place (X := VL) D₁ (1 - twoByTwoBondBellProjector (G := G) e₁)
      let K₂ := ManyBody.place (X := VL) D₂ (1 - twoByTwoBondBellProjector (G := G) e₂)
      have hcommK : Commute K₁ K₂ := by
        dsimp only [K₁, K₂]; simp only [ManyBody.place_sub, ManyBody.place_one]
        change (1 - ManyBody.place _ (twoByTwoBondBellProjector e₁)) *
            (1 - ManyBody.place _ (twoByTwoBondBellProjector e₂)) =
          (1 - ManyBody.place _ (twoByTwoBondBellProjector e₂)) *
            (1 - ManyBody.place _ (twoByTwoBondBellProjector e₁))
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        rw [(commute_place_bondBellProjector e₁ e₂).eq]; abel
      have hTE (e : TB) :
          (twoByTwoLocalAncillaInteraction ι).term (Sum.inr e) * Matrix.piKronecker E =
            Matrix.piKronecker E *
              ManyBody.place (X := VL) ({tT e, tH e} : Finset TV)
                (1 - twoByTwoBondBellProjector (G := G) e) := by
        rw [localAncilla_term_inr]
        exact (ManyBody.piKronecker_mul_place (X := AX) (Y := VL) E <| by
          change twoByTwoRegionAncillaEmbed ι {tT e, tH e} * _ =
            (twoByTwoRegionAncillaEmbed ι {tT e, tH e} * _ *
              (twoByTwoRegionAncillaEmbed ι {tT e, tH e})ᴴ) *
              twoByTwoRegionAncillaEmbed ι {tT e, tH e}
          rw [Matrix.mul_assoc, Matrix.mul_assoc, regionAncillaEmbed_conjTranspose_mul,
            Matrix.mul_one]).symm
      let D := T₁ * T₂ - T₂ * T₁
      have hDJ : D * Matrix.piKronecker J = 0 := by
        have hDB : D * Matrix.piKronecker E = 0 := by
          calc D * Matrix.piKronecker E =
                T₁ * (T₂ * Matrix.piKronecker E) - T₂ * (T₁ * Matrix.piKronecker E) := by
                  simp only [D, Matrix.sub_mul, Matrix.mul_assoc]
            _ = Matrix.piKronecker E * (K₁ * K₂ - K₂ * K₁) := by
                  rw [hTE e₂, hTE e₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTE e₁, hTE e₂,
                    Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
            _ = 0 := by rw [hcommK.eq, sub_self, Matrix.mul_zero]
        have hEJ : Matrix.piKronecker E * Matrix.piKronecker (fun v ↦ (E v)ᴴ) =
            Matrix.piKronecker J := by rw [Matrix.piKronecker_mul]
        rw [← hEJ, ← Matrix.mul_assoc, hDB, Matrix.zero_mul]
      have habs (a b : TB) :
          ((twoByTwoLocalAncillaInteraction ι).term (Sum.inr a) *
            (twoByTwoLocalAncillaInteraction ι).term (Sum.inr b)) *
            mask (({tT a, tH a} : Finset TV) ∪ {tT b, tH b}) =
          (twoByTwoLocalAncillaInteraction ι).term (Sum.inr a) *
            (twoByTwoLocalAncillaInteraction ι).term (Sum.inr b) := by
        rw [← hmask_mul]
        calc _ = (twoByTwoLocalAncillaInteraction ι).term (Sum.inr a) *
              ((twoByTwoLocalAncillaInteraction ι).term (Sum.inr b) * mask {tT a, tH a}) *
              mask {tT b, tH b} := by simp only [Matrix.mul_assoc]
          _ = ((twoByTwoLocalAncillaInteraction ι).term (Sum.inr a) * mask {tT a, tH a}) *
              ((twoByTwoLocalAncillaInteraction ι).term (Sum.inr b) * mask {tT b, tH b}) := by
                rw [(hmask_comm_T b {tT a, tH a}).eq]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [hT_absorb a, hT_absorb b]
      have hDmask : D * mask (D₁ ∪ D₂) = D := by
        dsimp only [D, T₁, T₂]; rw [Matrix.sub_mul, habs e₁ e₂]
        have h21 := habs e₂ e₁; rw [Finset.union_comm] at h21; rw [h21]
      obtain ⟨C, hC⟩ := ManyBody.exists_place_commutator_union (Out := AX) D₁ D₂
        (twoByTwoRegionAncillaEmbed ι D₁ * (1 - twoByTwoBondBellProjector (G := G) e₁) *
          (twoByTwoRegionAncillaEmbed ι D₁)ᴴ)
        (twoByTwoRegionAncillaEmbed ι D₂ * (1 - twoByTwoBondBellProjector (G := G) e₂) *
          (twoByTwoRegionAncillaEmbed ι D₂)ᴴ)
      have hDC : D = ManyBody.place (X := AX) (D₁ ∪ D₂) C := hC
      have hCJ : C * Matrix.piKronecker (fun w : (D₁ ∪ D₂ : Finset TV) ↦ J w.val) = 0 :=
        (ManyBody.place_mul_piKronecker_eq_zero_iff (X := AX) J C
          (Matrix.piKronecker_ne_zero fun v ↦ hJ0 v)).mp (by rw [← hDC]; exact hDJ)
      exact sub_eq_zero.mp <| by
        calc D = D * mask (D₁ ∪ D₂) := hDmask.symm
          _ = ManyBody.place (X := AX) (D₁ ∪ D₂)
                (C * Matrix.piKronecker (fun w : (D₁ ∪ D₂ : Finset TV) ↦ J w.val)) := by
                rw [hDC, hmask_place, ← ManyBody.place_mul]
          _ = 0 := by rw [hCJ, ManyBody.place_zero]

omit [Fintype P] in
private theorem twoByTwoEmbeddedBellState_eq_piKronecker_normalizedBell
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    (Ωanc ι).ofLp =
      Matrix.piKronecker (twoByTwoAncillaEmbedMatrix (width := width) (height := height) ι) *ᵥ
        regularMultigraphNormalizedBell tT tH (G := G) (fun _ ↦ Unit) := by
  classical
  let φ := pairToSiteEquiv (width := width) (height := height) (G := G)
  let eB : (TB → G) ≃ (TB → G × Fin 1) := (Equiv.refl TB).arrowCongr (multRegOneEquiv G)
  funext r
  have hnorm (η : (v : TV) → VL v) :
      regularMultigraphNormalizedBell tT tH (G := G) (fun _ ↦ Unit) η =
        ((Real.sqrt (Fintype.card G : ℝ) : ℂ) ^ Fintype.card TB)⁻¹ *
          if ∀ e : TB, (φ.symm η e).1 () = (φ.symm η e).2 () then 1 else 0 := by
    rw [regularMultigraphNormalizedBell_eq_prod_omegaVec,
      show (∏ e : TB, _) = ∏ e : TB, (Real.sqrt (Fintype.card G : ℝ) : ℂ)⁻¹ *
        if (φ.symm η e).1 () = (φ.symm η e).2 () then 1 else 0 from
        Finset.prod_congr rfl fun e _ ↦ by
          simp [Matrix.omegaVec_apply, φ, pairToSiteEquiv, one_div],
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_boole, inv_pow]
  rw [Matrix.piKronecker_mulVec_apply]
  simp_rw [twoByTwoAncillaEmbedMatrix, Matrix.of_apply, Fintype.prod_boole, ← funext_iff, hnorm]
  rw [← φ.sum_comp, show (∑ p : TB → (Unit → G) × (Unit → G),
      (if r = fun v ↦ ι (torusSurplusFinFourEquiv v (φ p v)) then (1 : ℂ) else 0) *
        (((Real.sqrt (Fintype.card G : ℝ) : ℂ) ^ Fintype.card TB)⁻¹ *
          if ∀ e : TB, (φ.symm (φ p) e).1 () = (φ.symm (φ p) e).2 () then 1 else 0)) =
      ((Real.sqrt (Fintype.card G : ℝ) : ℂ) ^ Fintype.card TB)⁻¹ *
        ∑ p : TB → (Unit → G) × (Unit → G),
          if (∀ e : TB, (p e).1 () = (p e).2 ()) ∧
              r = fun v ↦ ι (torusSurplusFinFourEquiv v (φ p v)) then 1 else 0 by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Equiv.symm_apply_apply]
    simp only [ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]]
  change ((Real.sqrt ((Fintype.card G : ℝ) * ((1 : ℕ) : ℝ)) : ℂ) ^ Fintype.card TB)⁻¹ *
      ∑ d : TB → G × Fin 1, _ = _
  rw [Nat.cast_one, mul_one, ← eB.sum_comp]; congr 1
  let diag : (TB → G) → (TB → (Unit → G) × (Unit → G)) :=
    fun d e ↦ (fun _ ↦ d e, fun _ ↦ d e)
  rw [← Finset.sum_subset (s₁ := Finset.univ.image diag) (Finset.subset_univ _)]
  · rw [Finset.sum_image fun d₁ _ d₂ _ h ↦ funext fun e ↦
        congrFun (congrArg Prod.fst (congrFun h e)) ()]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hdiag : ∀ e : TB, (diag d e).1 () = (diag d e).2 () := fun _ ↦ rfl
    simp only [hdiag, implies_true, true_and, multRegOneEmb]
    refine if_congr (Eq.congr_right (funext fun v ↦ congrArg ι (funext fun j ↦ ?_))) rfl rfl
    fin_cases j <;>
      simp [openLegConfig, multRegTorusLegEquiv, eB, multRegOneEquiv, multRegAct,
        HSMul.hSMul, SMul.smul] <;> rfl
  · intro p _ hp; refine ite_eq_right fun h ↦ (hp ?_).elim
    refine Finset.mem_image.mpr ⟨fun e ↦ (p e).1 (), Finset.mem_univ _, funext fun e ↦ ?_⟩
    exact Prod.ext (funext fun () ↦ rfl) (funext fun () ↦ h.1 e)

private theorem prod_one_sub_ancilla_terms (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    let l : List (TV ⊕ TB) :=
      (Finset.univ.toList.map Sum.inr) ++ (Finset.univ.toList.map Sum.inl)
    (l.map fun i ↦ (1 : Matrix (TV → Fin 3 → P) (TV → Fin 3 → P) ℂ) -
      (twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term i).prod =
      Matrix.vecMulVec (Ωanc ι).ofLp (star (Ωanc ι).ofLp) := by
  classical
  dsimp only
  let E := twoByTwoAncillaEmbedMatrix (width := width) (height := height) ι
  let J (v : TV) := E v * (E v)ᴴ
  let Eall : Matrix (TV → Fin 3 → P) ((v : TV) → VL v) ℂ := Matrix.piKronecker E
  have hJ_idem (v : TV) : J v * J v = J v := by
    calc J v * J v = E v * ((E v)ᴴ * E v) * (E v)ᴴ := by simp only [J, Matrix.mul_assoc]
      _ = J v := by rw [ancillaEmbed_conjTranspose_mul ι v, Matrix.mul_one]
  have hprodV : ((Finset.univ.toList.map Sum.inl).map fun i ↦
      (1 : Matrix (TV → Fin 3 → P) (TV → Fin 3 → P) ℂ) -
        (twoByTwoLocalAncillaInteraction ι).term i).prod = Eall * Eallᴴ := by
    have hlist : ∀ l : List TV,
        (l.map fun v ↦ (1 : Matrix (TV → Fin 3 → P) (TV → Fin 3 → P) ℂ) -
          (twoByTwoLocalAncillaInteraction ι).term (Sum.inl v)).prod =
        Matrix.piKronecker fun u : TV ↦ if u ∈ l.toFinset then J u else 1 := by
      intro l; induction l with
      | nil =>
        rw [List.map_nil, List.prod_nil, List.toFinset_nil]
        simp [Matrix.piKronecker_one]
      | cons a t ih =>
        rw [List.map_cons, List.prod_cons, ih, one_sub_term_inl_eq_piKronecker,
          Matrix.piKronecker_mul]
        refine congrArg Matrix.piKronecker (funext fun u ↦ ?_)
        by_cases ha : u = a
        · subst ha; by_cases ht : u ∈ t
          · simp only [↓reduceIte, List.mem_toFinset, ht, List.mem_cons, true_or]
            exact hJ_idem u
          · simp [ht]; rfl
        · by_cases ht : u ∈ t <;> simp [ha, ht]
    rw [List.map_map]; dsimp only [Function.comp_def]
    rw [hlist, Finset.toList_toFinset]
    rw [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
    refine congrArg Matrix.piKronecker (funext fun v ↦ ?_)
    simp [J]
  have hstepE (e : TB) :
      ((1 : Matrix (TV → Fin 3 → P) (TV → Fin 3 → P) ℂ) -
        (twoByTwoLocalAncillaInteraction ι).term (Sum.inr e)) * Eall =
      Eall * ManyBody.place (X := VL) ({tT e, tH e} : Finset TV)
        (twoByTwoBondBellProjector (G := G) e) := by
    have hT_E : (twoByTwoLocalAncillaInteraction ι).term (Sum.inr e) * Eall =
        Eall * ManyBody.place (X := VL) ({tT e, tH e} : Finset TV)
          (1 - twoByTwoBondBellProjector (G := G) e) := by
      rw [localAncilla_term_inr]
      exact (ManyBody.piKronecker_mul_place (X := AX) (Y := VL) E <| by
        change twoByTwoRegionAncillaEmbed ι {tT e, tH e} * _ =
          (twoByTwoRegionAncillaEmbed ι {tT e, tH e} * _ *
            (twoByTwoRegionAncillaEmbed ι {tT e, tH e})ᴴ) *
            twoByTwoRegionAncillaEmbed ι {tT e, tH e}
        rw [Matrix.mul_assoc, Matrix.mul_assoc, regionAncillaEmbed_conjTranspose_mul,
          Matrix.mul_one]).symm
    rw [Matrix.sub_mul, Matrix.one_mul, hT_E, ManyBody.place_sub, ManyBody.place_one,
      Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
  have hprodE_pull : ∀ l : List TB,
      (l.map fun e ↦ (1 : Matrix (TV → Fin 3 → P) (TV → Fin 3 → P) ℂ) -
        (twoByTwoLocalAncillaInteraction ι).term (Sum.inr e)).prod * Eall =
      Eall * (l.map fun e ↦ ManyBody.place (X := VL) ({tT e, tH e} : Finset TV)
        (twoByTwoBondBellProjector (G := G) e)).prod := by
    intro l; induction l with
    | nil => simp
    | cons e t ih =>
      rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hstepE e,
        Matrix.mul_assoc, List.map_cons, List.prod_cons]
  have hvirt_prod : (Finset.univ.toList.map fun e : TB ↦
      ManyBody.place (X := VL) ({tT e, tH e} : Finset TV)
        (twoByTwoBondBellProjector (G := G) e)).prod =
      Matrix.vecMulVec (regularMultigraphNormalizedBell tT tH (G := G) (fun _ ↦ Unit))
        (star (regularMultigraphNormalizedBell tT tH (G := G) (fun _ ↦ Unit))) := by
    let φ := pairToSiteEquiv (width := width) (height := height) (G := G)
    have hvirt_list : ∀ l : List TB, (l.map fun e : TB ↦
        ManyBody.place (X := VL) ({tT e, tH e} : Finset TV)
          (twoByTwoBondBellProjector (G := G) e)).prod =
        Matrix.reindex φ φ (Matrix.piKronecker fun e : TB ↦
          if e ∈ l.toFinset then singleBondBellProjector (G := G) else 1) := by
      intro l; induction l with
      | nil =>
        simp only [List.map_nil, List.prod_nil, List.toFinset_nil, Finset.notMem_empty, ↓reduceIte,
          Matrix.piKronecker_one]
        ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
      | cons a t ih =>
        rw [List.map_cons, List.prod_cons, ih, place_bondBellProjector_eq_reindex,
          place_singleBondBell_eq_piKronecker, ← Matrix.reindex_mul, Matrix.piKronecker_mul]
        congr 2; funext e; by_cases ha : e = a <;> by_cases ht : e ∈ t.toFinset
        · simp [ha, isStarProjection_singleBondBellProjector.isIdempotentElem.eq]
        · have ht' : a ∉ t := by simpa [ha] using ht
          simp [ha, ht']
        · simp [ha, ht]
        · simp [ha, ht]
    rw [hvirt_list]; ext η₁ η₂
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.piKronecker_apply,
      Matrix.vecMulVec_apply, Pi.star_apply]
    have hnorm (η : (v : TV) → VL v) :
        regularMultigraphNormalizedBell tT tH (G := G) (fun _ ↦ Unit) η =
          ∏ e : TB, if (φ.symm η e).1 () = (φ.symm η e).2 ()
            then (Real.sqrt (Fintype.card G : ℝ) : ℂ)⁻¹ else 0 := by
      rw [regularMultigraphNormalizedBell_eq_prod_omegaVec]
      refine Finset.prod_congr rfl fun e _ ↦ by
        simp [Matrix.omegaVec_apply, φ, pairToSiteEquiv, one_div]
    rw [hnorm η₁, hnorm η₂, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    simp only [Finset.toList_toFinset, Finset.mem_univ, ↓reduceIte, singleBondBellProjector,
      Matrix.of_apply, apply_ite star, star_zero]
    split_ifs with h1 h2 h3
    · have hsr : star ((Real.sqrt (Fintype.card G : ℝ) : ℂ)⁻¹) =
          (Real.sqrt (Fintype.card G : ℝ) : ℂ)⁻¹ := by simp
      rw [hsr]
      simpa using (Complex.ofReal_sqrt_inv_mul_self (Fintype.card G : ℝ) (Nat.cast_nonneg _)).symm
    all_goals first | (exfalso; tauto) | simp only [zero_mul, mul_zero]
  rw [List.map_append, List.prod_append, hprodV, ← Matrix.mul_assoc, List.map_map]
  dsimp only [Function.comp_def]; rw [hprodE_pull, Matrix.mul_assoc, hvirt_prod]
  ext r₁ r₂
  rw [twoByTwoEmbeddedBellState_eq_piKronecker_normalizedBell]
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η₁ _ ↦ Finset.sum_congr rfl fun η₂ _ ↦ ?_
  ring

/-- `twoByTwoLocalAncillaHamiltonian ι` is positive semidefinite. Source: SCP10, Obs. 6.5–6.6. -/
theorem posSemidef_twoByTwoLocalAncillaHamiltonian (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    (twoByTwoLocalAncillaHamiltonian (width := width) (height := height) ι).PosSemidef := by
  classical
  rw [twoByTwoLocalAncillaHamiltonian, ManyBody.LocalInteraction.hamiltonian]
  exact posSemidef_sum fun i _ ↦
    isStarProjection_posSemidef (isStarProjection_twoByTwoLocalAncillaInteraction_term ι i)

/-- **Uniform unit spectral gap of `H_anc^loc` (`width, height ≥ 1`):**
`1 - |Ω_anc⟩⟨Ω_anc| ≤ H_anc^loc`, independent of system size, group `G`, and dimension `|P|`.
Source: SCP10, Observations 6.5–6.6. -/
theorem twoByTwoGlobalAncillaProjector_le_localAncillaHamiltonian
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    twoByTwoGlobalAncillaProjector (width := width) (height := height) ι ≤
      twoByTwoLocalAncillaHamiltonian (width := width) (height := height) ι := by
  classical
  let l : List (TV ⊕ TB) :=
    (Finset.univ.toList.map Sum.inr) ++ (Finset.univ.toList.map Sum.inl)
  have hnodup : l.Nodup := List.nodup_append.mpr
    ⟨(Finset.nodup_toList _).map Sum.inr_injective,
     (Finset.nodup_toList _).map Sum.inl_injective,
     fun _ hx _ hy heq ↦ by
       rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
       rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; cases heq⟩
  have hmem : ∀ i : TV ⊕ TB, i ∈ l := fun i ↦ by cases i <;> simp [l]
  have hsum : (l.map (twoByTwoLocalAncillaInteraction ι).term).sum =
      twoByTwoLocalAncillaHamiltonian ι := by
    rw [twoByTwoLocalAncillaHamiltonian, ManyBody.LocalInteraction.hamiltonian,
      ← List.sum_toFinset _ hnodup]
    congr 1; ext i; simp [hmem i]
  obtain ⟨_, _, _, hgap⟩ := commuting_projectors_list_gap (twoByTwoLocalAncillaInteraction ι).term l
    (fun i _ ↦ isStarProjection_twoByTwoLocalAncillaInteraction_term ι i)
    (fun i _ j _ ↦ commute_twoByTwoLocalAncillaInteraction_term ι i j)
  rw [hsum, prod_one_sub_ancilla_terms] at hgap
  exact Matrix.le_iff.mpr hgap

omit [DecidableEq G] in
private theorem star_dotProduct_bell_eq_one (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    star (Ωanc ι).ofLp ⬝ᵥ (Ωanc ι).ofLp = 1 := by
  have hsq : ‖Ωanc ι‖ ^ 2 = 1 := by
    rw [norm_twoByTwoEmbeddedBellState (width := width) (height := height) ι]; norm_num
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hsq
  refine Complex.ext hsq ?_
  simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.one_im]
  exact Finset.sum_eq_zero fun x _ ↦ by ring

omit [DecidableEq G] in
private theorem vecMulVec_bell_mulVec_bell (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    Matrix.vecMulVec (Ωanc ι).ofLp (star (Ωanc ι).ofLp) *ᵥ (Ωanc ι).ofLp = (Ωanc ι).ofLp := by
  ext r; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply]
  calc ∑ r', (Ωanc ι).ofLp r * star ((Ωanc ι).ofLp r') * (Ωanc ι).ofLp r' =
        (Ωanc ι).ofLp r * (star (Ωanc ι).ofLp ⬝ᵥ (Ωanc ι).ofLp) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum, mul_assoc]
    _ = (Ωanc ι).ofLp r := by rw [star_dotProduct_bell_eq_one ι, mul_one]

/-- Every local term of `twoByTwoLocalAncillaInteraction ι` annihilates `Ω_anc`. SCP10, 6.5–6.6. -/
theorem twoByTwoLocalAncillaInteraction_term_mulVec_bell (ι : (Fin 4 → G) ↪ (Fin 3 → P))
    (i : TV ⊕ TB) :
    (twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term i *ᵥ
      (Ωanc ι).ofLp = 0 := by
  classical
  let l : List (TV ⊕ TB) := (Finset.univ.toList.map Sum.inr) ++ (Finset.univ.toList.map Sum.inl)
  obtain ⟨_, _, hann, _⟩ := commuting_projectors_list_gap (twoByTwoLocalAncillaInteraction ι).term l
    (fun j _ ↦ isStarProjection_twoByTwoLocalAncillaInteraction_term ι j)
    (fun j _ k _ ↦ commute_twoByTwoLocalAncillaInteraction_term ι j k)
  have h0 := hann i (by cases i <;> simp [l]); rw [prod_one_sub_ancilla_terms] at h0
  calc (twoByTwoLocalAncillaInteraction ι).term i *ᵥ (Ωanc ι).ofLp =
        ((twoByTwoLocalAncillaInteraction ι).term i *
          Matrix.vecMulVec (Ωanc ι).ofLp (star (Ωanc ι).ofLp)) *ᵥ (Ωanc ι).ofLp := by
          rw [← Matrix.mulVec_mulVec, vecMulVec_bell_mulVec_bell ι]
    _ = 0 := by rw [h0, Matrix.zero_mulVec]

/-- `twoByTwoLocalAncillaInteraction ι` is frustration-free. Source: SCP10, Obs. 6.5–6.6. -/
theorem isFrustrationFree_twoByTwoLocalAncillaInteraction (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    (twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).IsFrustrationFree := by
  classical
  refine ManyBody.Interaction.isFrustrationFree_of_zeroSpace_ne_bot
    (fun i ↦ isStarProjection_posSemidef
      (isStarProjection_twoByTwoLocalAncillaInteraction_term ι i))
    ((Submodule.ne_bot_iff _).mpr ⟨Ωanc ι,
      ManyBody.Interaction.mem_zeroSpace_iff.mpr
        (twoByTwoLocalAncillaInteraction_term_mulVec_bell ι),
      fun h0 ↦ by have := norm_twoByTwoEmbeddedBellState (width := width) (height := height) ι
                  simp [h0] at this⟩)

omit [DecidableEq G] in
/-- `twoByTwoGlobalAncillaProjector ι` is PSD with `ker = ℂ ∙ Ω_anc` and unit gap. SCP10, 6.6. -/
theorem posSemidef_and_ker_twoByTwoGlobalAncillaProjector (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    (twoByTwoGlobalAncillaProjector (width := width) (height := height) ι).PosSemidef ∧
      (Matrix.toEuclideanLin
        (twoByTwoGlobalAncillaProjector (width := width) (height := height) ι)).ker =
        ℂ ∙ Ωanc ι := by
  classical
  have hproj :
      IsStarProjection (twoByTwoGlobalAncillaProjector (width := width) (height := height) ι) := by
    refine IsStarProjection.one_sub ⟨?_, ?_⟩
    · change Matrix.vecMulVec _ _ * Matrix.vecMulVec _ _ = _
      ext r₁ r₂; rw [Matrix.mul_apply]; simp only [Matrix.vecMulVec_apply, Pi.star_apply]
      calc ∑ r', (Ωanc ι).ofLp r₁ * star ((Ωanc ι).ofLp r') *
              ((Ωanc ι).ofLp r' * star ((Ωanc ι).ofLp r₂)) =
            (Ωanc ι).ofLp r₁ * (star (Ωanc ι).ofLp ⬝ᵥ (Ωanc ι).ofLp) *
              star ((Ωanc ι).ofLp r₂) := by
              simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (Ωanc ι).ofLp r₁ * star ((Ωanc ι).ofLp r₂) := by
            rw [star_dotProduct_bell_eq_one ι, mul_one]
    · ext r₁ r₂; simp [Matrix.vecMulVec_apply, mul_comm]
  refine ⟨isStarProjection_posSemidef hproj, le_antisymm (fun ψ hψ ↦ ?_) ?_⟩
  · have hPψ : twoByTwoGlobalAncillaProjector (width := width) (height := height) ι *ᵥ ψ.ofLp = 0 :=
      congrArg WithLp.ofLp hψ
    rw [Submodule.mem_span_singleton]
    refine ⟨star (Ωanc ι).ofLp ⬝ᵥ ψ.ofLp, WithLp.ofLp_injective 2 <| funext fun r ↦ ?_⟩
    have hr := congrFun hPψ r
    rw [twoByTwoGlobalAncillaProjector, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hr
    rw [sub_eq_zero.mp hr]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    apply WithLp.ofLp_injective 2
    change twoByTwoGlobalAncillaProjector (width := width) (height := height) ι *ᵥ (Ωanc ι).ofLp = 0
    rw [twoByTwoGlobalAncillaProjector, Matrix.sub_mulVec, Matrix.one_mulVec,
      vecMulVec_bell_mulVec_bell ι, sub_self]

/-- `ker H_anc^loc = ℂ ∙ Ω_anc`: `Ω_anc` is the unique ground state of `H_anc^loc`. SCP10, 6.6. -/
theorem ker_twoByTwoLocalAncillaHamiltonian (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    (Matrix.toEuclideanLin
      (twoByTwoLocalAncillaHamiltonian (width := width) (height := height) ι)).ker =
      ℂ ∙ Ωanc ι := by
  classical
  let Hloc := twoByTwoLocalAncillaHamiltonian (width := width) (height := height) ι
  let Pglob := twoByTwoGlobalAncillaProjector (width := width) (height := height) ι
  have hΩ_ker : Ωanc ι ∈ (Matrix.toEuclideanLin Hloc).ker := by
    rw [LinearMap.mem_ker]; apply WithLp.ofLp_injective 2
    change (twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).hamiltonian *ᵥ
      (Ωanc ι).ofLp = 0
    rw [ManyBody.LocalInteraction.hamiltonian, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun i _ ↦ twoByTwoLocalAncillaInteraction_term_mulVec_bell ι i
  obtain ⟨hP_psd, hP_ker⟩ := posSemidef_and_ker_twoByTwoGlobalAncillaProjector
    (width := width) (height := height) ι
  refine le_antisymm (fun ψ hψ ↦ ?_) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hΩ_ker)
  have hdiff_psd : (Hloc - Pglob).PosSemidef :=
    Matrix.le_iff.mp (twoByTwoGlobalAncillaProjector_le_localAncillaHamiltonian ι)
  have hHψ : Hloc *ᵥ ψ.ofLp = 0 := congrArg WithLp.ofLp hψ
  have hq0 : star ψ.ofLp ⬝ᵥ (Pglob *ᵥ ψ.ofLp) +
      star ψ.ofLp ⬝ᵥ ((Hloc - Pglob) *ᵥ ψ.ofLp) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, hHψ, dotProduct_zero]
  have hPψ : Pglob *ᵥ ψ.ofLp = 0 :=
    hP_psd.dotProduct_mulVec_zero_iff.mp ((add_eq_zero_iff_of_nonneg
      (hP_psd.dotProduct_mulVec_nonneg ψ.ofLp)
      (hdiff_psd.dotProduct_mulVec_nonneg ψ.ofLp)).mp hq0).1
  rw [← hP_ker, LinearMap.mem_ker]
  exact WithLp.ofLp_injective 2 hPψ

end LocalAncillaHamiltonian

end TNLean.PEPS
