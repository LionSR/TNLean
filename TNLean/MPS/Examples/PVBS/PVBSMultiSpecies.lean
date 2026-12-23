/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.PVBS.PVBSComplexPhaseGap
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Multi-species product vacua with boundary states

Formalizes the `n`-species PVBS model of Bachmann and Nachtergaele (`arXiv:1112.4097` / PRB 86,
035149, Section II, eqs. (1)–(8)): two-site orthogonal projector `h_{q, η}`, `n = 1` recovery,
`𝒩_i` conservation, single-species periodic/open dispersions and critical gaplessness, exact `2^n`
open-chain ground space (`N ≥ n`, `∀ i, q i ≠ 0`), and multi-species periodic obstructions.

The full multi-species open-chain and periodic spectral-gap analysis — including the open-chain
refutation of the conjectured gap (`PVBSMultiSpeciesEdgeGapBound`, `PVBSMultiSpeciesEdgeSpinWave`)
and the exact periodic-ring thermodynamic gap (`PVBSMultiSpeciesPeriodicExactGap`) with its sharp
`N = n + 1` zero-vacuum obstruction (`PVBSMultiSpeciesPeriodicObstruction`) — is recorded in the
resolved note `docs/paper-gaps/bn12_pvbs_periodic_gap.tex`.
-/

open scoped Matrix InnerProductSpace ComplexOrder Topology
open ManyBody
open Matrix (toEuclideanLin)
open LinearMap (ker)
open Equiv (swap)
open Finset (univ)
open EuclideanSpace (single)
namespace MPSTensor
/-- A cached instance: `map_sum` and `map_zero` for a linear equivalence otherwise repeat a slow
search for this instance at every use. -/
private local instance (priority := high) addMonoidHomClass_linearEquiv {E F : Type*}
    [AddCommMonoid E] [AddCommMonoid F] [Module ℂ E] [Module ℂ F] :
    AddMonoidHomClass (E ≃ₗ[ℂ] F) E F where
  map_add f := f.map_add
  map_zero f := f.map_zero

variable {n : ℕ}

/-! ### Section 1: Two-site orthogonal projector, Hamiltonians, and species conservation -/

/-- Admissible exchange phases for the `n`-species PVBS model (arXiv:1112.4097, eqs. (1)–(3)). -/
structure IsPVBSExchangePhase (η : Fin n → Fin n → ℂ) : Prop where
  /-- Unit modulus on every pair. -/
  norm_eq_one : ∀ i j, ‖η i j‖ = 1
  /-- Conjugate symmetry under species exchange. -/
  conj_symm : ∀ i j, η j i = star (η i j)
  /-- Unit diagonal. -/
  diag_eq_one : ∀ i, η i i = 1
/-- Bosonic exchange phases `η i j = 1` are admissible. -/
theorem isPVBSExchangePhase_one (n : ℕ) : IsPVBSExchangePhase (fun _ _ : Fin n => (1 : ℂ)) :=
  ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ => rfl⟩
/-- Extended parameter on `Fin (n + 1)` assigning `1` to `0` and `q i` to `i.succ`. -/
def pvbsMultiExtParam (q : Fin n → ℂ) : Fin (n + 1) → ℂ := Fin.cases 1 q
/-- Extended exchange phase on `Fin (n + 1)` assigning `1` on vacuum pairs and `η i j` else. -/
def pvbsMultiExtPhase (η : Fin n → Fin n → ℂ) : Fin (n + 1) → Fin (n + 1) → ℂ :=
  Fin.cases (fun _ => 1) fun i => Fin.cases 1 fun j => η i j
/-- Two-site ground subspace of the `n`-species PVBS model (arXiv:1112.4097, eqs. (4)–(6)). -/
noncomputable def pvbsMultiTwoSiteGroundSpace (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Cfg (n + 1) 2)) :=
  Submodule.span ℂ ({single (![0, 0] : Cfg (n + 1) 2) (1 : ℂ)} ∪ {v | ∃ a b : Fin (n + 1), a < b ∧
    v = pvbsMultiExtParam q b • single (![a, b] : Cfg (n + 1) 2) (1 : ℂ) +
      (pvbsMultiExtPhase η a b * pvbsMultiExtParam q a) • single (![b, a] : Cfg (n + 1) 2) 1})
/-- Two-site orthogonal projector `h_{q, η}` onto `(pvbsMultiTwoSiteGroundSpace q η)ᗮ`. -/
noncomputable def pvbsMultiLocalMatrix (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) :
    Matrix (Cfg (n + 1) 2) (Cfg (n + 1) 2) ℂ :=
  (pvbsMultiTwoSiteGroundSpace q η)ᗮ.starProjectionMatrix
/-- Closed-form local projector formula on label pair `(a, b)` with amplitudes `x` and `y`. -/
noncomputable def pvbsLocalStep (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (a b : Fin (n + 1))
    (x y : ℂ) : ℂ :=
  if a = b then if a = 0 then 0 else x else
    let d : ℝ := ‖pvbsMultiExtParam q a‖ ^ 2 + ‖pvbsMultiExtParam q b‖ ^ 2
    if d = 0 then x else (((‖pvbsMultiExtParam q a‖ ^ 2 : ℝ) : ℂ) * x -
      pvbsMultiExtPhase η b a * star (pvbsMultiExtParam q a) * pvbsMultiExtParam q b * y) / (d : ℂ)
/-- Periodic `n`-species PVBS interaction on a ring of `N` sites. -/
noncomputable abbrev pvbsMultiRingInteraction (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (N : ℕ)
    [NeZero N] := Interaction.translationInvariant (α := Fin (n + 1)) N (pvbsMultiLocalMatrix q η)
/-- Open-chain `n`-species PVBS interaction on a chain of `N` sites. -/
noncomputable abbrev pvbsMultiOpenInteraction (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (N : ℕ) :=
  Interaction.chainTranslates (α := Fin (n + 1)) 2 N (pvbsMultiLocalMatrix q η)
/-- Diagonal species-number operator `𝒩_i` on `N` sites for species `i : Fin n`. -/
def pvbsSpeciesNumberMatrix (i : Fin n) (N : ℕ) : Matrix (Cfg (n + 1) N) (Cfg (n + 1) N) ℂ :=
  Matrix.diagonal fun σ => ((univ.filter fun x : Fin N => σ x = i.succ).card : ℂ)
/-- Diagonal total particle-number operator `𝒩 = ∑_i 𝒩_i` on `N` sites. -/
def pvbsTotalNumberMatrix (n N : ℕ) : Matrix (Cfg (n + 1) N) (Cfg (n + 1) N) ℂ :=
  Matrix.diagonal fun σ => ((univ.filter fun x : Fin N => σ x ≠ 0).card : ℂ)

scoped[MPSTensor.PVBS] notation "Hring" => pvbsMultiRingInteraction
scoped[MPSTensor.PVBS] notation "Hopen" => pvbsMultiOpenInteraction
scoped[MPSTensor.PVBS] notation "MSpace" => fun n N => EuclideanSpace ℂ (Cfg (n + 1) N)
scoped[MPSTensor.PVBS] notation "extP" => pvbsMultiExtParam
scoped[MPSTensor.PVBS] notation "extE" => pvbsMultiExtPhase

open scoped MPSTensor.PVBS

/-- When the right-site label has zero extended parameter (`extP q b = 0`), the local PVBS bond
projector acts as the identity (`pvbsLocalStep q η a b x y = x`), with zero hopping amplitude. -/
theorem pvbsLocalStep_of_right_zero (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    {a b : Fin (n + 1)} (hb : extP q b = 0) (x y : ℂ) :
    pvbsLocalStep q η a b x y = x := by
  have hb0 : b ≠ 0 := fun h => by simp [h, pvbsMultiExtParam] at hb
  unfold pvbsLocalStep
  by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_right (hab ▸ hb0)]
  · rw [ite_eq_right hab]
    by_cases hd : ‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 = 0
    · exact ite_eq_left hd
    · rw [ite_eq_right hd]; simp only [hb, norm_zero, sq, mul_zero, add_zero, zero_mul, sub_zero]
      have hne : ((‖extP q a‖ * ‖extP q a‖ : ℝ) : ℂ) ≠ 0 := by
        simp only [hb, norm_zero, sq, mul_zero, add_zero] at hd; exact_mod_cast hd
      rw [mul_div_cancel_left₀ x hne]
section LocalAndConservation
variable (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
theorem norm_pvbsMultiExtPhase_eq_one (hη : IsPVBSExchangePhase η) (a b : Fin (n + 1)) :
    ‖extE η a b‖ = 1 :=
  Fin.cases (by simp [pvbsMultiExtPhase])
    (fun i => Fin.cases (by simp [pvbsMultiExtPhase]) (hη.norm_eq_one i) b) a
theorem extE_conj (hη : IsPVBSExchangePhase η) (a b : Fin (n + 1)) :
    extE η b a = star (extE η a b) :=
  Fin.cases (Fin.cases (by simp [pvbsMultiExtPhase]) (fun _ => by simp [pvbsMultiExtPhase]) b)
    (fun i => Fin.cases (by simp [pvbsMultiExtPhase]) (hη.conj_symm i) b) a
theorem extE_mul_swap (hη : IsPVBSExchangePhase η) (a b : Fin (n + 1)) :
    extE η a b * extE η b a = 1 := by
  rw [extE_conj hη a b, mul_star_eq_norm_sq, norm_pvbsMultiExtPhase_eq_one hη]; norm_num
/-- `pvbsMultiLocalMatrix q η` is a Hermitian orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_pvbsMultiLocalMatrix (η : Fin n → Fin n → ℂ) :
    IsStarProjection (pvbsMultiLocalMatrix q η) :=
  Submodule.isStarProjection_starProjectionMatrix _
/-- `pvbsMultiLocalMatrix q η` is positive semidefinite. -/
theorem posSemidef_pvbsMultiLocalMatrix (η : Fin n → Fin n → ℂ) :
    (pvbsMultiLocalMatrix q η).PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff, pvbsMultiLocalMatrix,
    Submodule.toEuclideanLin_starProjectionMatrix]
  exact (Submodule.isSymmetricProjection_starProjection _).isPositive
private theorem pvbsLocalStep_eq_zero_of_rel {q : Fin n → ℂ} {a b : Fin (n + 1)} (hab : a ≠ b)
    {x y : ℂ} (hd : ‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 ≠ 0)
    (hrel : extP q a * x = extE η b a * extP q b * y) : pvbsLocalStep q η a b x y = 0 := by
  simp only [pvbsLocalStep, hab, ↓reduceIte, hd, div_eq_zero_iff]; left; push_cast
  linear_combination star (extP q a) * hrel - x * mul_star_eq_norm_sq (extP q a)
private theorem pvbsLocalStep_rel_of_eq_zero {q : Fin n → ℂ} {a b : Fin (n + 1)} (hab : a ≠ b)
    (hqa : extP q a ≠ 0) {x y : ℂ} (h0 : pvbsLocalStep q η a b x y = 0) :
    extP q a * x = extE η b a * extP q b * y := by
  have hd : 0 < ‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 := by have := norm_pos_iff.mpr hqa; positivity
  simp only [pvbsLocalStep, hab, ↓reduceIte, hd.ne'] at h0
  have hn := (div_eq_zero_iff.mp h0).resolve_right (Complex.ofReal_ne_zero.mpr hd.ne')
  apply mul_left_cancel₀ (star_ne_zero.mpr hqa); push_cast at hn
  linear_combination hn + x * mul_star_eq_norm_sq (extP q a)
/-- Explicit closed-form action of `h_{q, η}` (arXiv:1112.4097, Section II, eqs. (4)–(7)). -/
theorem pvbsMultiLocalMatrix_mulVec_apply (hη : IsPVBSExchangePhase η) (v : Cfg (n + 1) 2 → ℂ)
    (σ : Cfg (n + 1) 2) : (pvbsMultiLocalMatrix q η *ᵥ v) σ =
      pvbsLocalStep q η (σ 0) (σ 1) (v σ) (v (σ ∘ swap 0 1)) := by
  let w : MSpace n 2 := WithLp.toLp 2 fun τ =>
    pvbsLocalStep q η (τ 0) (τ 1) (v τ) (v (τ ∘ swap 0 1))
  have hw (a b : Fin (n + 1)) : w ![a, b] = pvbsLocalStep q η a b (v ![a, b]) (v ![b, a]) := by
    simp [w, show (![a, b] : Cfg (n + 1) 2) ∘ swap 0 1 = ![b, a] by ext k; fin_cases k <;> simp]
  have hpair {a b : Fin (n + 1)} (hab : a ≠ b) (hd : ‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 ≠ 0) :
      let α := (star (extP q b) * v ![a, b] + extE η b a * star (extP q a) * v ![b, a]) /
        ((‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 : ℝ) : ℂ)
      v ![a, b] - w ![a, b] = α * extP q b ∧ v ![b, a] - w ![b, a] = α * (extE η a b * extP q a) :=
    by
    simp only [hw, pvbsLocalStep, hab, hab.symm, ↓reduceIte, add_comm (‖extP q b‖ ^ 2), hd]
    set qa := extP q a; set qb := extP q b
    have hc : ((‖qa‖ : ℂ) ^ 2 + (‖qb‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd
    refine ⟨by
      push_cast; field_simp [hc]; linear_combination -v ![a, b] * mul_star_eq_norm_sq qb, by
      push_cast; field_simp [hc]
      linear_combination -(v ![b, a] * (‖qa‖ : ℂ) ^ 2) * extE_mul_swap hη a b -
        (v ![b, a] * extE η b a * extE η a b) * mul_star_eq_norm_sq qa⟩
  refine congrArg (fun u : MSpace n 2 => u σ) (show toEuclideanLin (pvbsMultiLocalMatrix q η)
      (WithLp.toLp 2 v) = w by
    rw [pvbsMultiLocalMatrix, Submodule.toEuclideanLin_starProjectionMatrix]
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (K := (pvbsMultiTwoSiteGroundSpace q η)ᗮ) ?_ (Submodule.le_orthogonal_orthogonal _ ?_)
    · rw [Submodule.mem_orthogonal]; intro u hu
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by
        simp [inner_add_left, hx, hy]) (fun _ _ _ hx => by simp [inner_smul_left, hx]) hu
      rintro _ (rfl | ⟨a, b, hab, rfl⟩)
      · simp [EuclideanSpace.inner_single_left, hw, pvbsLocalStep]
      · simp only [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left, map_one,
          one_mul, map_mul, ← RCLike.star_def, ← extE_conj hη a b]
        by_cases hd0 : ‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 = 0
        · set qa := extP q a; set qb := extP q b
          simp [norm_eq_zero.mp (by nlinarith only [sq_nonneg ‖qa‖, sq_nonneg ‖qb‖,
            hd0] : ‖qa‖ = 0),
            norm_eq_zero.mp (by nlinarith only [sq_nonneg ‖qa‖, sq_nonneg ‖qb‖, hd0] : ‖qb‖ = 0)]
        · obtain ⟨h1, h2⟩ := hpair hab.ne hd0
          rw [show w ![a, b] = v ![a, b] - (v ![a, b] - w ![a, b]) by ring,
            show w ![b, a] = v ![b, a] - (v ![b, a] - w ![b, a]) by ring, h1, h2]
          set qa := extP q a; set qb := extP q b
          have hc : ((‖qa‖ : ℂ) ^ 2 + (‖qb‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd0
          push_cast; field_simp [hc]
          linear_combination -(star qb * v ![a, b] + extE η b a * star qa * v ![b, a]) *
            (mul_star_eq_norm_sq qb + extE η b a * extE η a b * mul_star_eq_norm_sq qa +
              (‖qa‖ : ℂ) ^ 2 * extE_mul_swap hη a b)
    · let z : MSpace n 2 := WithLp.toLp 2 v - w
      have hp (a b : Fin (n + 1)) (hab : a < b) : z ![a, b] • single (![a, b] : Cfg (n + 1) 2) 1 +
          z ![b, a] • single (![b, a] : Cfg (n + 1) 2) 1 ∈ pvbsMultiTwoSiteGroundSpace q η := by
        by_cases hd0 : ‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 = 0
        · simp [z, hw, pvbsLocalStep, hab.ne, hab.ne', hd0, add_comm (‖extP q b‖ ^ 2)]
        · obtain ⟨h1, h2⟩ := hpair hab.ne hd0
          change (v ![a, b] - w ![a, b]) • _ + (v ![b, a] - w ![b, a]) • _ ∈ _
          rw [h1, h2, ← smul_smul, ← smul_smul, ← smul_add]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨a, b, hab, rfl⟩))
      change z ∈ pvbsMultiTwoSiteGroundSpace q η
      rw [show z = (2 : ℂ)⁻¹ • ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (z ![a, b] •
          single (![a, b] : Cfg (n + 1) 2) 1 + z ![b, a] • single (![b, a] : Cfg (n + 1) 2) 1) by
        ext τ; obtain ⟨c, d, rfl⟩ : ∃ c d, τ = ![c, d] := ⟨τ 0, τ 1, Matrix.eq_vecCons_fin_two τ⟩
        have h1 (a b : Fin (n + 1)) : (![c, d] : Cfg (n + 1) 2) = ![a, b] ↔ c = a ∧ d = b :=
          ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩
        simp [Pi.single_apply, Finset.sum_add_distrib, h1, ite_and]; ring]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
        lt_trichotomy a b |>.elim (hp a b) fun h => h.elim (fun hab => hab ▸ Fin.cases
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))))
          (fun _ => by simp [z, hw, pvbsLocalStep]) a) fun hba => by
            rw [add_comm (z ![a, b] • _)]; exact hp b a hba))
private theorem pvbsLocalStep_single_species_eq (η : Fin n → Fin n → ℂ) (i : Fin n)
    {a b : Fin (n + 1)} (ha : a = 0 ∨ a = i.succ) (hb : b = 0 ∨ b = i.succ) (x y : ℂ) :
    let a' : Fin 2 := if a = 0 then 0 else 1; let b' : Fin 2 := if b = 0 then 0 else 1
    pvbsLocalStep q η a b x y = ((((‖q i‖ ^ 2 : ℝ) : ℂ) * a'.val + b'.val) * x -
      (if a' = b' then 0 else (if a' = 0 then q i else star (q i)) * y)) /
        (1 + (‖q i‖ ^ 2 : ℝ) : ℂ) := by
  have hd1 : (1 + ‖q i‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hc : (1 + (‖q i‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd1
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp [pvbsLocalStep]
  · simp [pvbsLocalStep, pvbsMultiExtParam, pvbsMultiExtPhase, hd1, (Fin.succ_ne_zero i).symm]
  · simp [pvbsLocalStep, pvbsMultiExtParam, pvbsMultiExtPhase,
      show (‖q i‖ ^ 2 + 1 : ℝ) ≠ 0 by positivity, add_comm]
  · simp only [pvbsLocalStep, Fin.succ_ne_zero, ↓reduceIte, Fin.val_one, Nat.cast_one, mul_one,
      sub_zero, Complex.ofReal_pow]; field_simp [hc]; ring
/-- Explicit action of a cyclic bond term of `pvbsMultiRingInteraction q η N` (`2 ≤ N`). -/
theorem toEuclideanLin_pvbsMultiRingInteraction_term_apply (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin N) (v : MSpace n N) (σ : Cfg (n + 1) N) : haveI : NeZero N := ⟨by omega⟩;
    toEuclideanLin ((Hring q η N).term i) v σ = pvbsLocalStep q η (σ i) (σ (cyclicForwardSite i 1))
      (v σ) (v (σ ∘ swap i (cyclicForwardSite i 1))) := by
  let : NeZero N := ⟨by omega⟩; change ((Hring q η N).term i *ᵥ v.ofLp) σ = _
  rw [Interaction.translationInvariant_term_of_le _ hN i, placeAlong_mulVec_apply_of _ _ v.ofLp σ
    (replaceWindow 2 i σ) (replaceWindow_ringWindow hN i σ)
    (fun τ _ hv => replaceWindow_of_forall_ringWindow_ne hN i σ τ hv)]
  have h1 : replaceWindow 2 i σ (extractWindow 2 i σ) = σ :=
    replaceWindow_extractWindow 2 i σ
  have h2 : replaceWindow 2 i σ (extractWindow 2 i σ ∘ swap 0 1) =
      σ ∘ swap i (cyclicForwardSite i 1) := by
    rw [replaceWindow_extractWindow_comp_swap hN i σ 0 1]
    simp [cyclicForwardSite, Nat.mod_eq_of_lt i.isLt]
  change (pvbsMultiLocalMatrix q η *ᵥ fun τ => v.ofLp (replaceWindow 2 i σ τ))
    (fun u => σ (ringWindow hN i u)) = _
  rw [show (fun u : Fin 2 => σ (ringWindow hN i u)) = extractWindow 2 i σ from funext fun u => by
      simp [ringWindow_apply, extractWindow]; rfl, pvbsMultiLocalMatrix_mulVec_apply q hη, h1, h2]
  simp [extractWindow, cyclicForwardSite, Nat.mod_eq_of_lt i.isLt]
/-- Explicit action of a bond term of `pvbsMultiOpenInteraction q η N` (`2 ≤ N`). -/
theorem toEuclideanLin_pvbsMultiOpenInteraction_term_apply (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin (N + 1 - 2)) (v : MSpace n N) (σ : Cfg (n + 1) N) :
    toEuclideanLin ((Hopen q η N).term i) v σ = pvbsLocalStep q η (σ ⟨i.val, by omega⟩)
      (σ ⟨i.val + 1, by omega⟩) (v σ) (v (σ ∘ swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)) := by
  let : NeZero N := ⟨by omega⟩
  rw [Interaction.chainTranslates_term_eq_translationInvariant_term _ (by omega : 0 < 2),
    toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN,
    show cyclicForwardSite (⟨i.val, by omega⟩ : Fin N) 1 = ⟨i.val + 1, by omega⟩ from
      Fin.ext (by simp only [cyclicForwardSite]; exact Nat.mod_eq_of_lt (by omega))]
private theorem commute_of_localStep {q : Fin n → ℂ} {N : ℕ}
    (M : Matrix (Cfg (n + 1) N) (Cfg (n + 1) N) ℂ) (a b : Fin N) (i : Fin n)
    (hM : ∀ v σ, (M *ᵥ v) σ = pvbsLocalStep q η (σ a) (σ b) (v σ) (v (σ ∘ swap a b))) :
    Commute M (pvbsSpeciesNumberMatrix i N) := by
  have hcnt (σ : Cfg (n + 1) N) : (univ.filter fun x : Fin N => (σ ∘ swap a b) x = i.succ).card =
      (univ.filter fun x : Fin N => σ x = i.succ).card :=
    Finset.card_bij (fun x _ => swap a b x) (fun _ hx => by simpa using hx)
      (fun _ _ _ _ h => (swap a b).injective h)
      (fun y hy => ⟨swap a b y, by simpa using hy, by simp⟩)
  apply Matrix.mulVec_injective; funext v σ
  simp only [← Matrix.mulVec_mulVec, pvbsSpeciesNumberMatrix, Matrix.mulVec_diagonal, hM, hcnt]
  unfold pvbsLocalStep; dsimp only; split_ifs <;> ring
/-- The two-site projector `h_{q, η}` commutes with every species-number operator `𝒩_i`. -/
theorem commute_pvbsMultiLocalMatrix_speciesNumber (hη : IsPVBSExchangePhase η) (i : Fin n) :
    Commute (pvbsMultiLocalMatrix q η) (pvbsSpeciesNumberMatrix i 2) :=
  commute_of_localStep _ 0 1 i (pvbsMultiLocalMatrix_mulVec_apply q hη)
/-- Periodic `n`-species PVBS Hamiltonians commute with every species-number operator `𝒩_i`. -/
theorem commute_pvbsMultiRingInteraction_hamiltonian_speciesNumber (hη : IsPVBSExchangePhase η)
    {N : ℕ} (hN : 2 ≤ N) (i : Fin n) : haveI : NeZero N := ⟨by omega⟩;
    Commute (Hring q η N).hamiltonian (pvbsSpeciesNumberMatrix i N) :=
  let : NeZero N := ⟨by omega⟩
  Commute.sum_left univ _ _ fun k _ => commute_of_localStep _ k _ i fun v =>
    toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k (WithLp.toLp 2 v)
/-- Open-chain `n`-species PVBS Hamiltonians commute with every species-number operator `𝒩_i`. -/
theorem commute_pvbsMultiOpenInteraction_hamiltonian_speciesNumber (hη : IsPVBSExchangePhase η)
    (N : ℕ) (i : Fin n) : Commute (Hopen q η N).hamiltonian (pvbsSpeciesNumberMatrix i N) :=
  Commute.sum_left univ _ _ fun k _ => have hN : 2 ≤ N := by have := k.isLt; omega
    commute_of_localStep _ ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ i fun v =>
      toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη hN k (WithLp.toLp 2 v)
end LocalAndConservation
/-- At `n = 1`, `pvbsMultiLocalMatrix q η` recovers `parentInteraction (pvbsTensor (q 0)) 2`. -/
theorem pvbsMultiLocalMatrix_one_eq_parentInteraction (q : Fin 1 → ℂ) {η : Fin 1 → Fin 1 → ℂ}
    (hη : IsPVBSExchangePhase η) :
    pvbsMultiLocalMatrix q η = LinearMap.toMatrix' (parentInteraction (pvbsTensor (q 0)) 2) := by
  apply Matrix.mulVec_injective; funext v σ
  rw [LinearMap.toMatrix'_mulVec, pvbsMultiLocalMatrix_mulVec_apply q hη,
    parentInteraction_pvbs_complex_two_apply]
  simpa [show ∀ x : Fin 2, (if x = 0 then (0 : Fin 2) else 1) = x from fun x => by
    fin_cases x <;> rfl] using pvbsLocalStep_single_species_eq q η 0
    (by generalize σ 0 = a; fin_cases a <;> simp) (by generalize σ 1 = b; fin_cases b <;> simp)
    (v σ) (v (σ ∘ swap 0 1))

/-! ### Section 2: Single-species embedding, exact dispersions, and critical gaplessness -/

open Classical in
/-- Isometric embedding of `ℓ²({0, 1}^N)` into `ℓ²({0, ..., n}^N)` as species `i : Fin n`. -/
noncomputable def pvbsSpeciesEmbed (i : Fin n) (N : ℕ) :
    EuclideanSpace ℂ (Cfg 2 N) →ₗ[ℂ] MSpace n N where
  toFun v := WithLp.toLp 2 fun τ =>
    if ∀ x, τ x = 0 ∨ τ x = i.succ then v (fun x => if τ x = 0 then 0 else 1) else 0
  map_add' _ _ := by ext τ; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext τ; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
/-- Single-species one-particle state in species `i : Fin n` with spatial amplitude `f`. -/
noncomputable abbrev pvbsMultiOneParticle {N : ℕ} (i : Fin n) (f : Fin N → ℂ) :=
  pvbsSpeciesEmbed i N (WithLp.toLp 2 (SpinChain.oneMagnon f))
/-- Periodic one-particle Fourier mode in species `i : Fin n` with wave number `m : Fin N`. -/
noncomputable abbrev pvbsMultiFourierMode (i : Fin n) (N : ℕ) (m : Fin N) :=
  pvbsSpeciesEmbed i N (pvbsFourierMode N m)
/-- Open-chain one-particle Dirichlet standing-wave eigenmode in species `i : Fin n`. -/
noncomputable abbrev pvbsMultiOpenMode (q : Fin n → ℂ) (i : Fin n) (N : ℕ) (m : Fin (N - 1)) :=
  pvbsMultiOneParticle i ((pvbsOpenOneParticleFactor (q i) N)ᴴ *ᵥ
    (pvbsPhaseGauge (q i).arg (N - 1) *ᵥ pvbsDirichletSine N m))

section Dispersions
variable (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}

private theorem pvbsSpeciesEmbed_injective (i : Fin n) (N : ℕ) :
    Function.Injective (pvbsSpeciesEmbed i N) := fun u v h => by
  classical
  ext σ; have hτ := congrArg (fun w : MSpace n N => w (fun x => if σ x = 0 then 0 else i.succ)) h
  simp only [pvbsSpeciesEmbed, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp] at hτ
  rwa [ite_eq_left (fun x => by split_ifs <;> simp), ite_eq_left (fun x => by split_ifs <;> simp),
    show (fun x => if (if σ x = 0 then (0 : Fin (n + 1)) else i.succ) = 0 then (0 : Fin 2) else 1) =
      σ from funext fun x => by generalize σ x = a; fin_cases a <;> simp] at hτ
private theorem pvbsMultiRingTerm_speciesEmbed (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N)
    (k : Fin N) (i : Fin n) (v : EuclideanSpace ℂ (Cfg 2 N)) : haveI : NeZero N := ⟨by omega⟩;
    toEuclideanLin ((Hring q η N).term k) (pvbsSpeciesEmbed i N v) = pvbsSpeciesEmbed i N
      (toEuclideanLin ((parentRingInteraction (pvbsTensor (q i)) 2 N).term k) v) := by
  let : NeZero N := ⟨by omega⟩; ext σ
  have hsw : (∀ x, (σ ∘ swap k (cyclicForwardSite k 1)) x = 0 ∨
      (σ ∘ swap k (cyclicForwardSite k 1)) x = i.succ) ↔ (∀ x, σ x = 0 ∨ σ x = i.succ) :=
    ⟨fun h x => by have := h (swap k (cyclicForwardSite k 1) x)
                   rwa [Function.comp_apply, Equiv.swap_apply_self] at this, fun h x => h _⟩
  rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k]
  change pvbsLocalStep q η (σ k) (σ (cyclicForwardSite k 1)) _ _ = if ∀ x, σ x = 0 ∨ σ x = i.succ
    then toEuclideanLin ((parentRingInteraction (pvbsTensor (q i)) 2 N).term k) v
      (fun x => if σ x = 0 then 0 else 1) else 0
  by_cases hc : ∀ x, σ x = 0 ∨ σ x = i.succ
  · rw [ite_eq_left hc, pvbsLocalStep_single_species_eq q η i (hc k) (hc _),
      toEuclideanLin_parentRingInteraction_term_pvbs_complex_apply (q i) hN k]
    simp only [pvbsSpeciesEmbed, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, hc,
      forall_const, ↓reduceIte, Function.comp_def]
  · simp only [pvbsSpeciesEmbed, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, hc,
      mt hsw.mp hc, ↓reduceIte]; simp [pvbsLocalStep]
/-- Intertwining of `H^{ring}_{q, η, N}` with the one-species periodic parent at `q i`. -/
theorem toEuclideanLin_pvbsMultiRingInteraction_speciesEmbed (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin n) (v : EuclideanSpace ℂ (Cfg 2 N)) : haveI : NeZero N := ⟨by omega⟩;
    toEuclideanLin (Hring q η N).hamiltonian (pvbsSpeciesEmbed i N v) = pvbsSpeciesEmbed i N
      (toEuclideanLin (parentRingInteraction (pvbsTensor (q i)) 2 N).hamiltonian v) := by
  let : NeZero N := ⟨by omega⟩; simp only [Interaction.hamiltonian, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => pvbsMultiRingTerm_speciesEmbed q hη hN k i v
/-- Intertwining of `H^{open}_{q, η, N}` with the one-species open parent at `q i`. -/
theorem toEuclideanLin_pvbsMultiOpenInteraction_speciesEmbed (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin n) (v : EuclideanSpace ℂ (Cfg 2 N)) :
    toEuclideanLin (Hopen q η N).hamiltonian (pvbsSpeciesEmbed i N v) = pvbsSpeciesEmbed i N
      (toEuclideanLin (parentChainInteraction (pvbsTensor (q i)) 2 N).hamiltonian v) := by
  let : NeZero N := ⟨by omega⟩; simp only [Interaction.hamiltonian, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Interaction.chainTranslates_term_eq_translationInvariant_term _ (by omega : 0 < 2),
    Interaction.chainTranslates_term_eq_translationInvariant_term _ (by omega : 0 < 2)]
  exact pvbsMultiRingTerm_speciesEmbed q hη hN ⟨k.val, by omega⟩ i v
/-- Invariance and exact action of `H^{ring}_{q, η, N}` on each one-particle sector `ℋ_i^(1)`. -/
theorem toEuclideanLin_pvbsMultiRingInteraction_oneParticle (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin n) (f : Fin N → ℂ) : haveI : NeZero N := ⟨by omega⟩;
    toEuclideanLin (Hring q η N).hamiltonian (pvbsMultiOneParticle i f) =
      pvbsMultiOneParticle i fun j => f j - (star (q i) * f (cyclicSuccessorEquiv N j) +
        q i * f ((cyclicSuccessorEquiv N).symm j)) / (1 + (‖q i‖ ^ 2 : ℝ) : ℂ) :=
  let : NeZero N := ⟨by omega⟩
  (toEuclideanLin_pvbsMultiRingInteraction_speciesEmbed q hη hN i _).trans <|
    congrArg (pvbsSpeciesEmbed i N)
      (toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_oneMagnon (q i) hN f)
/-- Invariance and bidiagonal factorization of `H^{open}_{q, η, N}` on each `ℋ_i^(1)`. -/
theorem toEuclideanLin_pvbsMultiOpenInteraction_oneParticle (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin n) (f : Fin N → ℂ) :
    toEuclideanLin (Hopen q η N).hamiltonian (pvbsMultiOneParticle i f) = pvbsMultiOneParticle i
      (((pvbsOpenOneParticleFactor (q i) N)ᴴ * pvbsOpenOneParticleFactor (q i) N) *ᵥ f) :=
  (toEuclideanLin_pvbsMultiOpenInteraction_speciesEmbed q hη hN i _).trans <|
    congrArg (pvbsSpeciesEmbed i N)
      (toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_oneMagnon (q i) hN f)
/-- Exact periodic one-particle Fourier dispersion (arXiv:1112.4097, Section II, eq. (8)). -/
theorem toEuclideanLin_pvbsMultiRingInteraction_fourierMode (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin n) (m : Fin N) : haveI : NeZero N := ⟨by omega⟩;
    pvbsMultiFourierMode i N m ≠ 0 ∧ toEuclideanLin (Hring q η N).hamiltonian
      (pvbsMultiFourierMode i N m) =
        (pvbsPeriodicDispersion ‖q i‖ (q i).arg N m : ℂ) • pvbsMultiFourierMode i N m := by
  let : NeZero N := ⟨by omega⟩
  have heig :=
    toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_fourierMode ‖q i‖ (q i).arg hN m
  rw [Complex.norm_mul_exp_arg_mul_I (q i)] at heig
  exact ⟨fun h => pvbsFourierMode_ne_zero N m
      (pvbsSpeciesEmbed_injective i N (h.trans (map_zero _).symm)),
    by rw [toEuclideanLin_pvbsMultiRingInteraction_speciesEmbed q hη hN, heig, map_smul]⟩
/-- Exact open-chain Dirichlet dispersion, independent of `arg (q i)` and `η`. -/
theorem toEuclideanLin_pvbsMultiOpenInteraction_openMode (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin n) (m : Fin (N - 1)) : pvbsMultiOpenMode q i N m ≠ 0 ∧
      toEuclideanLin (Hopen q η N).hamiltonian (pvbsMultiOpenMode q i N m) =
        (pvbsOpenDispersion ‖q i‖ N m : ℂ) • pvbsMultiOpenMode q i N m := by
  obtain ⟨hne, heig⟩ := toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_openMode (q i) hN m
  exact ⟨fun h => hne (pvbsSpeciesEmbed_injective i N (h.trans (map_zero _).symm)),
    by rw [toEuclideanLin_pvbsMultiOpenInteraction_speciesEmbed q hη hN, heig, map_smul]⟩
/-- Open-chain critical gaplessness: if `∃ i, ‖q i‖ = 1`, no uniform positive gap exists. -/
theorem not_exists_pos_uniform_gap_pvbsMultiOpen_of_exists_norm_eq_one (hη : IsPVBSExchangePhase η)
    (hcrit : ∃ i : Fin n, ‖q i‖ = 1) : ¬ ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, 2 ≤ N → N₀ ≤ N →
      IsGapped (Hopen q η N).hamiltonian 0 γ := by
  obtain ⟨i, hi⟩ := hcrit; rintro ⟨γ, hγ, N₀, hgap⟩
  have hle : γ ≤ 0 := ge_of_tendsto (by simpa [hi] using tendsto_pvbsOpenOneParticleGap (q i)) (by
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with N hN
    have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
    obtain ⟨hne, heig⟩ := toEuclideanLin_pvbsMultiOpenInteraction_openMode q hη hN2 i ⟨0, by omega⟩
    have hpos : 0 < pvbsOpenDispersion ‖q i‖ N ⟨0, by omega⟩ := by
      simpa [pvbsOpenDispersion, hi] using
        pvbs_bulk_gap_lt_open_oneParticle_gap (q i) (norm_pos_iff.mp (by linarith only [hi])) hN2
    rcases (hgap hN2 ((le_max_left _ _).trans hN)).2 _ (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr heig, hne⟩) with h0 | hle
    · exact absurd (Complex.ofReal_injective h0) hpos.ne'
    · simpa [pvbsOpenDispersion, hi] using Complex.real_le_real.mp hle); linarith only [hγ, hle]
/-- Periodic critical gaplessness: if `∃ i, ‖q i‖ = 1`, no uniform positive periodic gap exists. -/
theorem not_exists_pos_uniform_gap_pvbsMultiRing_of_exists_norm_eq_one (hη : IsPVBSExchangePhase η)
    (hcrit : ∃ i : Fin n, ‖q i‖ = 1) : ¬ ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (hN : 2 ≤ N),
      N₀ ≤ N → haveI : NeZero N := ⟨by omega⟩; IsGapped (Hring q η N).hamiltonian 0 γ := by
  obtain ⟨i, hi⟩ := hcrit; rintro ⟨γ, hγ, N₀, hgap⟩
  have ht : Filter.Tendsto (fun N : ℕ => 1 - Real.cos (2 * Real.pi / N)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.cos_zero, sub_self] using (tendsto_const_nhds (x := 1)).sub
      ((Real.continuous_cos.tendsto 0).comp
        (Filter.Tendsto.div_atTop tendsto_const_nhds tendsto_natCast_atTop_atTop))
  have hle : γ ≤ 0 := ge_of_tendsto ht (by
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with N hN
    have hN2 : 2 ≤ N := (le_max_right _ _).trans hN; let : NeZero N := ⟨by omega⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    set t : ℝ := -(q i).arg * N / (2 * Real.pi); set k : ℤ := ⌊t⌋ + 1
    set φ : ℝ := 2 * Real.pi * k / N + (q i).arg
    have hφ : 0 < φ ∧ φ ≤ 2 * Real.pi / N := by
      rw [show φ = 2 * Real.pi / N * ((k : ℝ) - t) by
        dsimp only [φ, t]; field_simp [Real.pi_ne_zero, hNpos.ne']; ring]
      exact ⟨mul_pos (div_pos Real.two_pi_pos hNpos)
          (by push_cast [k]; linarith only [Int.lt_floor_add_one t]),
        mul_le_of_le_one_right (div_nonneg Real.two_pi_pos.le hNpos.le)
          (by push_cast [k]; linarith only [Int.floor_le t])⟩
    have h2pi : 2 * Real.pi / N ≤ Real.pi := by
      rw [div_le_iff₀ hNpos]; nlinarith only [Real.pi_pos, show (2 : ℝ) ≤ N by exact_mod_cast hN2,
        hN2]
    let m : Fin N := ⟨(k : ZMod N).val, ZMod.val_lt _⟩
    have hcos : Real.cos (2 * Real.pi * m.val / N + (q i).arg) = Real.cos φ := by
      obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((m.val : ℤ) - k) N).mp (by simp [m])
      have hmk : (m.val : ℝ) - k = (N : ℝ) * r := by exact_mod_cast hr
      rw [show 2 * Real.pi * m.val / N + (q i).arg = φ + r * (2 * Real.pi) by
        dsimp only [φ]; field_simp [hNpos.ne']; linear_combination 2 * Real.pi * hmk,
        Real.cos_add_int_mul_two_pi]
    have hlt1 : Real.cos φ < 1 := by
      simpa only [Real.cos_zero] using
        Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hφ.2.trans h2pi) hφ.1
    have hle2 := Real.strictAntiOn_cos.antitoneOn ⟨hφ.1.le, hφ.2.trans h2pi⟩
      ⟨by positivity, h2pi⟩ hφ.2
    obtain ⟨hne, heig⟩ := toEuclideanLin_pvbsMultiRingInteraction_fourierMode q hη hN2 i m
    rw [hi] at heig
    rcases (hgap N hN2 ((le_max_left _ _).trans hN)).2 _ (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr heig, hne⟩) with h0 | hγle
    · have := Complex.ofReal_injective h0; simp only [pvbsPeriodicDispersion, hcos] at this
      norm_num at this; linarith only [hlt1, this]
    · have := Complex.real_le_real.mp hγle; simp only [pvbsPeriodicDispersion, hcos] at this
      norm_num at this; linarith only [hle2, this]); linarith only [hγ, hle]
end Dispersions

/-! ### Section 3: Exact `2^n`-dimensional open-chain ground space -/

/-- A multi-species configuration has no duplicate particle species. -/
def NoDuplicateSpecies {N : ℕ} (σ : Cfg (n + 1) N) : Prop :=
  ∀ x y : Fin N, σ x ≠ 0 → σ x = σ y → x = y
/-- The finite set of particle species present in configuration `σ`. -/
def pvbsSpeciesSet {N : ℕ} (σ : Cfg (n + 1) N) : Finset (Fin n) :=
  univ.filter fun i : Fin n => ∃ x : Fin N, σ x = i.succ
/-- Geometric-and-inversion amplitude of a multi-species PVBS open-chain configuration. -/
noncomputable def pvbsMultiWeight {N : ℕ} (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    (σ : Cfg (n + 1) N) : ℂ :=
  (∏ x : Fin N, extP q (σ x) ^ x.val) * ∏ p : Fin N × Fin N,
    if p.1 < p.2 ∧ σ p.2 < σ p.1 then extE η (σ p.2) (σ p.1) else 1
open Classical in
/-- Explicit zero-energy open-chain boundary state `ψ_S` (arXiv:1112.4097, eqs. (1)–(3)). -/
noncomputable def pvbsMultiOpenGroundState (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    (N : ℕ) (S : Finset (Fin n)) : MSpace n N :=
  WithLp.toLp 2 fun σ =>
    if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S then pvbsMultiWeight q η σ else 0

scoped[MPSTensor.PVBS] notation "wt" => pvbsMultiWeight
scoped[MPSTensor.PVBS] notation "ψOpen" => pvbsMultiOpenGroundState

section OpenGroundSpace
variable {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}

private theorem pvbsMultiOpen_mem_ker_iff (N : ℕ) (v : MSpace n N) :
    v ∈ ker (toEuclideanLin (Hopen q η N).hamiltonian) ↔
      ∀ k : Fin (N + 1 - 2), toEuclideanLin ((Hopen q η N).term k) v = 0 :=
  Interaction.mem_ker_toEuclideanLin_hamiltonian_iff fun k => Matrix.nonneg_iff_posSemidef.mp <|
    Interaction.ofPlaceAlong_term_nonneg _ (fun _ => (posSemidef_pvbsMultiLocalMatrix q η).nonneg) k
private theorem wt_ne_zero {N : ℕ} (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η)
    (σ : Cfg (n + 1) N) : wt q η σ ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun x _ =>
      pow_ne_zero _ (Fin.cases one_ne_zero hq (σ x)))
    (Finset.prod_ne_zero_iff.mpr fun _ _ => by
      split_ifs; exacts [norm_pos_iff.mp (by
        rw [norm_pvbsMultiExtPhase_eq_one hη]; exact zero_lt_one), one_ne_zero])
/-- Two distinct factors split off a finite product. -/
theorem prod_erase_two {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (f : ι → ℂ) : ∏ x : ι, f x = f a * (f b * ∏ x ∈ (univ.erase a).erase b, f x) := by
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
private theorem wt_adjacent_swap {N : ℕ} (hη : IsPVBSExchangePhase η) (σ : Cfg (n + 1) N) {k : ℕ}
    (hk : k + 1 < N) (hne : σ ⟨k, by omega⟩ ≠ σ ⟨k + 1, hk⟩) :
    extP q (σ ⟨k, by omega⟩) * wt q η σ = extE η (σ ⟨k + 1, hk⟩) (σ ⟨k, by omega⟩) *
      extP q (σ ⟨k + 1, hk⟩) * wt q η (σ ∘ swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) := by
  classical
  let i0 : Fin N := ⟨k, by omega⟩; let i1 : Fin N := ⟨k + 1, hk⟩; let τ := swap i0 i1
  have hi01 : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
  have hgeom : extP q (σ i0) * (∏ x : Fin N, extP q (σ x) ^ x.val) =
      extP q (σ i1) * (∏ x : Fin N, extP q (σ (τ x)) ^ x.val) := by
    rw [prod_erase_two hi01 (fun x => extP q (σ x) ^ x.val),
      prod_erase_two hi01 (fun x => extP q (σ (τ x)) ^ x.val),
      show (∏ x ∈ (univ.erase i0).erase i1, extP q (σ (τ x)) ^ x.val) =
        ∏ x ∈ (univ.erase i0).erase i1, extP q (σ x) ^ x.val from Finset.prod_congr rfl fun x hx =>
        by dsimp only [τ]; rw [Equiv.swap_apply_of_ne_of_ne
          (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1]]
    simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right, i0, i1, pow_succ]; ring
  let invF (ρ : Cfg (n + 1) N) (p : Fin N × Fin N) : ℂ :=
    if p.1 < p.2 ∧ ρ p.2 < ρ p.1 then extE η (ρ p.2) (ρ p.1) else 1
  have hinv : (∏ p : Fin N × Fin N, invF σ p) =
      extE η (σ i1) (σ i0) * ∏ p : Fin N × Fin N, invF (σ ∘ τ) p := by
    have hpne : (i0, i1) ≠ (i1, i0) := fun h => hi01 (congrArg Prod.fst h)
    have h10 (ρ : Cfg (n + 1) N) : invF ρ (i1, i0) = 1 :=
      ite_eq_right fun h => absurd h.1 (not_lt.mpr (by simp [Fin.le_def, i0, i1]))
    rw [← Fintype.prod_equiv (Equiv.prodCongr τ τ) (fun p => invF (σ ∘ τ) (τ p.1, τ p.2))
      (invF (σ ∘ τ)) (fun _ => rfl), prod_erase_two hpne (invF σ), prod_erase_two hpne,
      show ∏ p ∈ (univ.erase (i0, i1)).erase (i1, i0), invF σ p =
        ∏ p ∈ (univ.erase (i0, i1)).erase (i1, i0), invF (σ ∘ τ) (τ p.1, τ p.2) from
        Finset.prod_congr rfl fun p hp => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hp
          have hlt : p.1 < p.2 ↔ τ p.1 < τ p.2 := by
            simp only [ne_eq, Prod.ext_iff, Fin.ext_iff, i0, i1] at hp
            simp only [τ, Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff, i0, i1]
            split_ifs <;> (try dsimp only) <;> omega
          simp [invF, τ, hlt]]
    simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right, h10, one_mul]
    rw [show invF σ (i0, i1) = extE η (σ i1) (σ i0) * invF (σ ∘ τ) (i0, i1) by
      simp only [invF, Function.comp_apply, τ, Equiv.swap_apply_left, Equiv.swap_apply_right,
        show i0 < i1 by simp [Fin.lt_def, i0, i1], true_and]
      rcases lt_or_gt_of_ne hne with hab | hba
      · rw [ite_eq_right (not_lt.mpr hab.le), ite_eq_left hab]; exact (extE_mul_swap hη _ _).symm
      · rw [ite_eq_left hba, ite_eq_right (not_lt.mpr hba.le), mul_one]]; ring
  change extP q (σ i0) * ((∏ x, extP q (σ x) ^ x.val) * ∏ p, invF σ p) = extE η (σ i1) (σ i0) *
    extP q (σ i1) * ((∏ x, extP q (σ (τ x)) ^ x.val) * ∏ p, invF (σ ∘ τ) p)
  rw [hinv]; linear_combination (extE η (σ i1) (σ i0) * ∏ p, invF (σ ∘ τ) p) * hgeom
/-- Every boundary state `ψ_S` lies in `ker H^{open}_{q, η, N}` (`∀ i, q i ≠ 0`). -/
theorem pvbsMultiOpenGroundState_mem_ker (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) (N : ℕ)
    (S : Finset (Fin n)) : ψOpen q η N S ∈ ker (toEuclideanLin (Hopen q η N).hamiltonian) := by
  rw [pvbsMultiOpen_mem_ker_iff]; intro k; have hN : 2 ≤ N := by have := k.isLt; omega
  ext σ; rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη hN k]
  let i0 : Fin N := ⟨k.val, by omega⟩; let i1 : Fin N := ⟨k.val + 1, by omega⟩; let τ := swap i0 i1
  have hswapS : (NoDuplicateSpecies (σ ∘ τ) ∧ pvbsSpeciesSet (σ ∘ τ) = S) ↔
      (NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S) := by
    refine and_congr ⟨fun h x y hx hxy => τ.injective (h (τ x) (τ y) ?_ ?_),
      fun h x y hx hxy => τ.injective (h _ _ hx hxy)⟩ ?_
    · rw [Function.comp_apply, Equiv.swap_apply_self]; exact hx
    · rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_self, Equiv.swap_apply_self]
      exact hxy
    · rw [show pvbsSpeciesSet (σ ∘ τ) = pvbsSpeciesSet σ by
        ext i; simp only [pvbsSpeciesSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.comp_apply]
        exact ⟨fun ⟨x, hx⟩ => ⟨τ x, hx⟩,
          fun ⟨y, hy⟩ => ⟨τ y, by rw [Equiv.swap_apply_self]; exact hy⟩⟩]
  change pvbsLocalStep q η (σ i0) (σ i1) _ _ = 0; by_cases h01 : σ i0 = σ i1
  · simp only [pvbsLocalStep, h01, ↓reduceIte, pvbsMultiOpenGroundState, WithLp.ofLp_toLp]
    split_ifs with h0 hS; · rfl
    · exact absurd (congrArg Fin.val (hS.1 i0 i1 (h01 ▸ h0) h01)) (by simp [i0, i1])
    · rfl
  · simp only [pvbsMultiOpenGroundState, WithLp.ofLp_toLp]
    by_cases hS : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S
    · rw [ite_eq_left hS, ite_eq_left (hswapS.mpr hS)]
      have hd : ‖extP q (σ i0)‖ ^ 2 + ‖extP q (σ i1)‖ ^ 2 ≠ 0 := by
        have := norm_pos_iff.mpr (Fin.cases one_ne_zero hq (σ i0) : extP q (σ i0) ≠ 0); positivity
      exact pvbsLocalStep_eq_zero_of_rel h01 hd (wt_adjacent_swap hη σ (k := k.val) (by omega) h01)
    · rw [ite_eq_right hS, ite_eq_right (mt hswapS.mp hS)]; simp [pvbsLocalStep]
/-- Open-chain boundary states for distinct species subsets are orthogonal. -/
theorem inner_pvbsMultiOpenGroundState_eq_zero (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (N : ℕ)
    {S₁ S₂ : Finset (Fin n)} (hS : S₁ ≠ S₂) : ⟪ψOpen q η N S₁, ψOpen q η N S₂⟫_ℂ = 0 := by
  classical
  simp only [PiLp.inner_apply, RCLike.inner_apply, pvbsMultiOpenGroundState]
  exact Finset.sum_eq_zero fun σ _ => by
    by_cases h1 : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S₁ <;> simp [h1, hS]
private theorem exists_cfg_of_speciesSet {N : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ N) :
    ∃ σ : Cfg (n + 1) N, NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S := by
  refine ⟨fun x => if hx : x.val < S.card then (S.orderEmbOfFin rfl ⟨x.val, hx⟩).succ else 0,
    fun x y hx hxy => ?_, ?_⟩
  · dsimp only at hx hxy; split_ifs at hx hxy
    · exact Fin.ext (by
        simpa using congrArg Fin.val ((S.orderEmbOfFin rfl).injective (Fin.succ_injective n hxy)))
    · exact absurd hxy (Fin.succ_ne_zero _)
    · exact absurd rfl hx
    · exact absurd rfl hx
  · ext i; simp only [pvbsSpeciesSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, hx⟩ => by split_ifs at hx; exacts [Fin.succ_injective n hx ▸
        Finset.orderEmbOfFin_mem S rfl _, absurd hx (Fin.succ_ne_zero _).symm], fun hi => by
      obtain ⟨r, hr⟩ : i ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
      exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hS⟩, by simp [r.isLt, hr]⟩⟩
/-- For nonzero `q` and admissible `η`, `ψ_S` is nonzero whenever `S.card ≤ N`. -/
theorem pvbsMultiOpenGroundState_ne_zero (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {N : ℕ}
    {S : Finset (Fin n)} (hS : S.card ≤ N) : ψOpen q η N S ≠ 0 := fun h0 => by
  classical
  obtain ⟨σ, hnd, hset⟩ := exists_cfg_of_speciesSet (N := N) hS
  have hval := congrArg (fun v : MSpace n N => v σ) h0
  simp only [pvbsMultiOpenGroundState, hnd, hset, and_self, ↓reduceIte, PiLp.zero_apply] at hval
  exact wt_ne_zero hq hη σ hval
private theorem perm_invariant_of_adjacent_swap {α β : Type*} {N : ℕ} (f : (Fin N → α) → β)
    (hadj : ∀ (σ : Fin N → α) (k : ℕ) (hk : k + 1 < N),
      f (σ ∘ swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) = f σ)
    (σ : Fin N → α) (π : Equiv.Perm (Fin N)) : f (σ ∘ π) = f σ := by
  have hlt : ∀ d (a b : Fin N), a.val + d = b.val → ∀ ρ, f (ρ ∘ swap a b) = f ρ := fun d => by
    induction d with
    | zero => intro a b hab ρ; rw [show a = b from Fin.ext (by omega)]; simp
    | succ d ih =>
      intro a b hab ρ; by_cases hd : d = 0
      · subst hd; rw [show b = ⟨a.val + 1, by omega⟩ from Fin.ext hab.symm]; exact hadj ρ a.val _
      · let m : Fin N := ⟨a.val + d, by omega⟩
        rw [Equiv.swap_comm, ← Equiv.swap_mul_swap_mul_swap (y := m)
          (Fin.ne_of_val_ne (by dsimp [m]; omega)) (Fin.ne_of_val_ne (by omega)),
          show b = ⟨m.val + 1, by dsimp [m]; omega⟩ from Fin.ext (by dsimp [m]; omega)]
        exact (hadj _ m.val (by dsimp [m]; omega)).trans
          ((ih a m rfl _).trans (hadj ρ m.val (by dsimp [m]; omega)))
  induction π using Equiv.Perm.swap_induction_on generalizing σ with
  | one => rfl
  | swap_mul g a b _ ih =>
    refine (ih (σ ∘ swap a b)).trans ?_; rcases lt_trichotomy a b with hab | rfl | hba
    · exact hlt (b.val - a.val) a b (by omega) σ
    · simp
    · rw [Equiv.swap_comm]; exact hlt (a.val - b.val) b a (by omega) σ
private theorem exists_perm_of_same_speciesSet {N : ℕ} {σ τ : Cfg (n + 1) N}
    (hσ : NoDuplicateSpecies σ) (hτ : NoDuplicateSpecies τ)
    (heq : pvbsSpeciesSet σ = pvbsSpeciesSet τ) : ∃ π : Equiv.Perm (Fin N), τ = σ ∘ π := by
  classical
  have hmem (ρ₁ ρ₂ : Cfg (n + 1) N) (h : pvbsSpeciesSet ρ₁ = pvbsSpeciesSet ρ₂) (x : Fin N)
      (hx : ρ₁ x ≠ 0) : ∃ y : Fin N, ρ₂ y = ρ₁ x := by
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hx
    have h1 : i ∈ pvbsSpeciesSet ρ₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi.symm⟩
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp (h ▸ h1)).2; exact ⟨y, hy.trans hi⟩
  let g (y : {y : Fin N // τ y ≠ 0}) : {x : Fin N // σ x ≠ 0} :=
    ⟨(hmem τ σ heq.symm y.val y.property).choose, by
      rw [(hmem τ σ heq.symm y.val y.property).choose_spec]; exact y.property⟩
  have hg (y) : σ (g y).val = τ y.val := (hmem τ σ heq.symm y.val y.property).choose_spec
  let eNz : {y : Fin N // τ y ≠ 0} ≃ {x : Fin N // σ x ≠ 0} := Equiv.ofBijective g
    ⟨fun y₁ y₂ h => Subtype.ext
      (hτ _ _ y₁.property (by rw [← hg y₁, ← hg y₂, congrArg Subtype.val h])),
     fun x => by
       obtain ⟨y, hy⟩ := hmem σ τ heq x.val x.property
       exact ⟨⟨y, hy ▸ x.property⟩,
         Subtype.ext (hσ _ _ (by rw [hg, hy]; exact x.property) ((hg _).trans hy))⟩⟩
  let eZ : {y : Fin N // ¬ τ y ≠ 0} ≃ {x : Fin N // ¬ σ x ≠ 0} := Fintype.equivOfCardEq <| by
    have := Fintype.card_subtype_compl (fun x : Fin N => σ x ≠ 0)
    have := Fintype.card_subtype_compl (fun y : Fin N => τ y ≠ 0)
    have := Fintype.card_congr eNz; omega
  refine ⟨(Equiv.sumCompl (fun y : Fin N => τ y ≠ 0)).symm.trans
    ((eNz.sumCongr eZ).trans (Equiv.sumCompl (fun x : Fin N => σ x ≠ 0))), funext fun y => ?_⟩
  simp only [Function.comp_apply, Equiv.trans_apply]; by_cases hy : τ y ≠ 0
  · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun y : Fin N => τ y ≠ 0) hy]
    exact (hg ⟨y, hy⟩).symm
  · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun y : Fin N => τ y ≠ 0) hy]
    exact (not_not.mp hy).trans (not_not.mp (eZ ⟨y, hy⟩).property).symm
/-- Exact spanning theorem for `ker H^{open}_{q, η, N}` when `∀ i, q i ≠ 0`
(Bachmann--Nachtergaele, arXiv:1112.4097, Section II, eqs. (1)–(6)). -/
theorem ker_pvbsMultiOpenInteraction_eq_span (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η)
    (N : ℕ) : ker (toEuclideanLin (Hopen q η N).hamiltonian) =
      Submodule.span ℂ
        (Set.range fun S : {S : Finset (Fin n) // S.card ≤ N} => ψOpen q η N S.val) :=
  by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨S, hS⟩ =>
    hS ▸ pvbsMultiOpenGroundState_mem_ker hq hη N S.val)
  intro v hv; let r : Cfg (n + 1) N → ℂ := fun σ => v σ / wt q η σ
  have hker := (pvbsMultiOpen_mem_ker_iff (q := q) (η := η) N v).mp hv
  have hqext : ∀ a : Fin (n + 1), extP q a ≠ 0 := Fin.cases one_ne_zero hq
  have hadj (σ : Cfg (n + 1) N) (k : ℕ) (hk : k + 1 < N) :
      r (σ ∘ swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) = r σ := by
    let i0 : Fin N := ⟨k, by omega⟩; let i1 : Fin N := ⟨k + 1, hk⟩; by_cases h01 : σ i0 = σ i1
    · rw [show σ ∘ swap i0 i1 = σ from funext fun x => by
        simp only [Function.comp_apply, Equiv.swap_apply_def]
        split_ifs with h0 h1
        · rw [h0]; exact h01.symm
        · rw [h1]; exact h01
        · rfl]
    · have hk0 := congrArg (fun w : MSpace n N => w σ) (hker ⟨k, by omega⟩)
      rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega)] at hk0; dsimp only [r]
      rw [div_eq_div_iff (wt_ne_zero hq hη _) (wt_ne_zero hq hη _)]
      have hηne : extE η (σ i1) (σ i0) ≠ 0 :=
        norm_pos_iff.mp (by rw [norm_pvbsMultiExtPhase_eq_one hη]; exact zero_lt_one)
      apply mul_left_cancel₀ (mul_ne_zero hηne (hqext (σ i1)))
      linear_combination wt q η σ * (pvbsLocalStep_rel_of_eq_zero h01 (hqext (σ i0)) hk0).symm +
        v σ * wt_adjacent_swap hη σ hk h01
  have hperm := perm_invariant_of_adjacent_swap r hadj
  have hdup (σ : Cfg (n + 1) N) (hnot : ¬ NoDuplicateSpecies σ) : v σ = 0 := by
    unfold NoDuplicateSpecies at hnot; push Not at hnot; obtain ⟨a, b, ha0, hab_eq, hne⟩ := hnot
    wlog hab : a < b generalizing a b
    · exact this b a (hab_eq ▸ ha0) hab_eq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hab) hne.symm)
    let i1 : Fin N := ⟨a.val + 1, by omega⟩; let π := swap i1 b
    have hπ0 : π a = a := Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [i1]; omega))
      hab.ne
    have h0 := congrArg (fun w : MSpace n N => w (σ ∘ π)) (hker ⟨a.val, by omega⟩)
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega)] at h0
    have hr0 : r (σ ∘ π) = 0 := by
      simp [r, show v (σ ∘ π) = 0 by simpa [hπ0, π, i1, hab_eq.symm, pvbsLocalStep, ha0] using h0]
    rw [hperm σ π] at hr0; exact (div_eq_zero_iff.mp hr0).resolve_right (wt_ne_zero hq hη σ)
  have hcard_le (σ : Cfg (n + 1) N) : (pvbsSpeciesSet σ).card ≤ N :=
    (Finset.card_le_card_of_injOn Fin.succ (fun i hi => by
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
      (fun _ _ _ _ h => Fin.succ_injective n h)).trans
      (by simpa using Finset.card_image_le (s := (univ : Finset (Fin N))) (f := σ))
  rw [show v = ∑ S : {S : Finset (Fin n) // S.card ≤ N},
      r (exists_cfg_of_speciesSet (N := N) S.property).choose • ψOpen q η N S.val by
    ext σ; simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      pvbsMultiOpenGroundState]
    by_cases hnd : NoDuplicateSpecies σ
    · let S₀ : {S : Finset (Fin n) // S.card ≤ N} := ⟨pvbsSpeciesSet σ, hcard_le σ⟩
      rw [Finset.sum_eq_single S₀ (fun S _ hne => by
        simp [show pvbsSpeciesSet σ ≠ S.val from fun h => hne (Subtype.ext h.symm)]) (by simp)]
      simp only [S₀, hnd, and_self, ↓reduceIte]
      obtain ⟨hnd0, hset0⟩ := (exists_cfg_of_speciesSet (N := N) S₀.property).choose_spec
      obtain ⟨π, hπ⟩ := exists_perm_of_same_speciesSet hnd0 hnd hset0
      rw [show r (exists_cfg_of_speciesSet (N := N) S₀.property).choose = r σ by rw [hπ, hperm _ π]]
      exact (div_mul_cancel₀ _ (wt_ne_zero hq hη σ)).symm
    · rw [hdup σ hnd, Finset.sum_eq_zero fun _ _ => by simp [hnd]]]
  exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)
/-- Exact dimension `∑_{k=0}^{min(n, N)} choose n k` of `ker H^{open}_{q, η, N}` (`∀ i, q i ≠ 0`)
(Bachmann--Nachtergaele, arXiv:1112.4097, Section II, eqs. (1)–(6)). -/
theorem finrank_ker_pvbsMultiOpenInteraction (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η)
    (N : ℕ) : Module.finrank ℂ (ker (toEuclideanLin (Hopen q η N).hamiltonian)) =
      ∑ k ∈ Finset.range (min n N + 1), Nat.choose n k := by
  classical
  let f (S : {S : Finset (Fin n) // S.card ≤ N}) := ψOpen q η N S.val
  have hli : LinearIndependent ℂ f := Fintype.linearIndependent_iff.mpr fun a ha S => by
    have hS := congrArg (⟪f S, ·⟫_ℂ) ha
    simp only [inner_zero_right, inner_sum, inner_smul_right] at hS
    rw [Finset.sum_eq_single S (fun T _ hTS => by
      rw [inner_pvbsMultiOpenGroundState_eq_zero q η N (fun h => hTS (Subtype.ext h.symm)),
        mul_zero]) (by simp)] at hS
    exact (mul_eq_zero.mp hS).resolve_right
      ((inner_self_ne_zero (𝕜 := ℂ)).mpr (pvbsMultiOpenGroundState_ne_zero hq hη S.property))
  rw [ker_pvbsMultiOpenInteraction_eq_span hq hη N, finrank_span_eq_card hli, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (min n N + 1))
      fun S hS => Finset.mem_range.mpr (by have := S.card_le_univ; simp at this hS; omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [show ((univ.filter fun S : Finset (Fin n) => S.card ≤ N).filter fun S => S.card = k) =
      Finset.powersetCard k (univ : Finset (Fin n)) by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]; exact ⟨fun h => h.2, fun h => ⟨by simp at hk; omega, h⟩⟩,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
/-- Exact `2^n`-dimensional open-chain ground space whenever `N ≥ n` (`∀ i, q i ≠ 0`). -/
theorem finrank_ker_pvbsMultiOpenInteraction_of_le (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η)
    {N : ℕ} (hN : n ≤ N) :
    Module.finrank ℂ (ker (toEuclideanLin (Hopen q η N).hamiltonian)) = 2 ^ n := by
  rw [finrank_ker_pvbsMultiOpenInteraction hq hη N, min_eq_left hN, Nat.sum_range_choose]
end OpenGroundSpace

/-! ### Section 4: Multi-species periodic obstructions -/

open Classical in
/-- Symmetric `N`-species state `∑_{π ∈ S_N} |π(0)+1, ..., π(N-1)+1⟩` on a small ring `N ≤ n`. -/
noncomputable def pvbsMultiRingSymmState {N : ℕ} (hNn : N ≤ n) : MSpace n N :=
  WithLp.toLp 2 fun σ =>
    if ∃ π : Equiv.Perm (Fin N), σ = fun x => (Fin.castLE hNn (π x)).succ then 1 else 0
/-- On a small ring `2 ≤ N ≤ n` with `q i = c ≠ 0` and `η = 1`, `pvbsMultiRingSymmState` is nonzero,
orthogonal to the vacuum, and lies in `ker H^{ring}_{q, 1, N}`, giving `finrank ≥ 2`. -/
theorem pvbsMultiRingSymmState_mem_ker_and_finrank_ge_two {N : ℕ} (hN : 2 ≤ N) (hNn : N ≤ n)
    {c : ℂ} (hc : c ≠ 0) : haveI : NeZero N := ⟨by omega⟩;
    let H := (Hring (fun _ : Fin n => c) (fun _ _ => 1) N).hamiltonian
    pvbsMultiRingSymmState hNn ≠ 0 ∧ ⟪single (0 : Cfg (n + 1) N) 1,
      pvbsMultiRingSymmState hNn⟫_ℂ = 0 ∧ pvbsMultiRingSymmState hNn ∈ ker (toEuclideanLin H) ∧
      2 ≤ Module.finrank ℂ (ker (toEuclideanLin H)) := by
  let : NeZero N := ⟨by omega⟩; let q : Fin n → ℂ := fun _ => c
  let η : Fin n → Fin n → ℂ := fun _ _ => 1; have hη := isPVBSExchangePhase_one n
  let vac : MSpace n N := single 0 1; let ψ := pvbsMultiRingSymmState hNn
  have hne : ψ ≠ 0 := fun h0 => one_ne_zero <| by
    have h1 := congrArg (fun w : MSpace n N => w fun x => (Fin.castLE hNn x).succ) h0
    rwa [show ψ = pvbsMultiRingSymmState hNn from rfl, pvbsMultiRingSymmState, WithLp.ofLp_toLp,
      ite_eq_left ⟨1, rfl⟩] at h1
  have horth : ⟪vac, ψ⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    simp only [ψ, pvbsMultiRingSymmState, WithLp.ofLp_toLp, ite_eq_right_iff]
    rintro ⟨π, h0⟩; exact absurd (congrFun h0 ⟨0, by omega⟩) (Fin.succ_ne_zero _).symm
  have hpsd (k : Fin N) := Matrix.nonneg_iff_posSemidef.mp <|
    Interaction.translationInvariant_term_nonneg (N := N)
      (posSemidef_pvbsMultiLocalMatrix q η).nonneg k
  have hker_symm : ψ ∈ ker (toEuclideanLin (Hring q η N).hamiltonian) := by
    rw [Interaction.mem_ker_toEuclideanLin_hamiltonian_iff hpsd]; intro k; ext σ
    rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k]
    let j := cyclicForwardSite k 1
    have hkj : k ≠ j := by
      simpa [j, cyclicSuccessorEquiv_apply] using (cyclicSuccessorEquiv_ne hN k).symm
    have hsw : (∃ π : Equiv.Perm (Fin N), σ ∘ swap k j = fun x => (Fin.castLE hNn (π x)).succ) ↔
        (∃ π : Equiv.Perm (Fin N), σ = fun x => (Fin.castLE hNn (π x)).succ) :=
      ⟨fun ⟨π, h⟩ => ⟨π * swap k j, funext fun x => by
        have := congrFun h (swap k j x)
        rwa [Function.comp_apply, Equiv.swap_apply_self] at this⟩,
       fun ⟨π, h⟩ => ⟨π * swap k j, funext fun x => by simpa using congrFun h (swap k j x)⟩⟩
    change pvbsLocalStep q η (σ k) (σ j) (ψ σ) (ψ (σ ∘ swap k j)) = 0
    simp only [ψ, pvbsMultiRingSymmState, WithLp.ofLp_toLp]
    by_cases hσ : ∃ π : Equiv.Perm (Fin N), σ = fun x => (Fin.castLE hNn (π x)).succ
    · obtain ⟨π, rfl⟩ := hσ; rw [ite_eq_left ⟨π, rfl⟩, ite_eq_left (hsw.mpr ⟨π, rfl⟩)]
      exact pvbsLocalStep_eq_zero_of_rel (fun h => hkj (π.injective (Fin.castLE_injective hNn
        (Fin.succ_injective n h)))) (by simpa [pvbsMultiExtParam, q] using
          (by have := norm_pos_iff.mpr hc; positivity : ‖c‖ ^ 2 + ‖c‖ ^ 2 ≠ 0))
        (by simp [pvbsMultiExtParam, pvbsMultiExtPhase, q, η])
    · rw [ite_eq_right hσ, ite_eq_right (mt hsw.mp hσ)]; simp [pvbsLocalStep]
  have hker_vac : vac ∈ ker (toEuclideanLin (Hring q η N).hamiltonian) := by
    rw [Interaction.mem_ker_toEuclideanLin_hamiltonian_iff hpsd]; intro k; ext σ
    rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k]; by_cases h0 : σ = 0
    · subst h0; simp [pvbsLocalStep]
    · simp [vac, h0, show σ ∘ swap k (cyclicForwardSite k 1) ≠ 0 from fun h => h0 (funext fun x =>
        by have := congrFun h (swap k (cyclicForwardSite k 1) x)
           rwa [Function.comp_apply, Equiv.swap_apply_self] at this), pvbsLocalStep]
  refine ⟨hne, horth, hker_symm, ?_⟩
  have hli : LinearIndependent ℂ (![⟨vac, hker_vac⟩, ⟨ψ, hker_symm⟩] :
      Fin 2 → ker (toEuclideanLin (Hring q η N).hamiltonian)) :=
    linearIndependent_fin2.mpr ⟨fun h => hne (congrArg Subtype.val h), fun a ha => by
      have h1 : a • ψ = vac := by simpa using congrArg Subtype.val ha
      have h0 : ⟪vac, a • ψ⟫_ℂ = ⟪vac, vac⟫_ℂ := by rw [h1]
      rw [inner_smul_right, horth, mul_zero, show ⟪vac, vac⟫_ℂ = 1 by simp [vac]] at h0
      exact one_ne_zero h0.symm⟩
  simpa using hli.fintype_card_le_finrank
/-- Configuration placing species `a` at site `0`, species `b` at site `1`, and `0` elsewhere. -/
def pvbsBoundPairCfg {N : ℕ} (a b : Fin n) : Cfg (n + 1) N :=
  fun x => if x.val = 0 then a.succ else if x.val = 1 then b.succ else 0
private theorem pvbsBoundPairCfg_of_two_le {N : ℕ} {a b : Fin n} {x : Fin N} (hx : 2 ≤ x.val) :
    pvbsBoundPairCfg a b x = 0 := by
  simp [pvbsBoundPairCfg, show x.val ≠ 0 by omega, show x.val ≠ 1 by omega]
/-- Normalized bosonic adjacent two-species bound pair `(|1,2,0⋯0⟩ + |2,1,0⋯0⟩) / √2`. -/
noncomputable def pvbsMultiBoundPair {N : ℕ} (hn : 2 ≤ n) : MSpace n N :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (single (pvbsBoundPairCfg ⟨0, by omega⟩ ⟨1, by omega⟩) (1 : ℂ) +
    single (pvbsBoundPairCfg ⟨1, by omega⟩ ⟨0, by omega⟩) (1 : ℂ))
/-- Exact norm (`1`), particle number (`2`), and periodic energy (`1`) of `pvbsMultiBoundPair`
for `n ≥ 2`, `N ≥ 3`, equal nonzero `q i = c`, and `η = 1`. -/
theorem pvbsMultiBoundPair_energy {N : ℕ} (hn : 2 ≤ n) (hN : 3 ≤ N) {c : ℂ} (hc : c ≠ 0) :
    haveI : NeZero N := ⟨by omega⟩; let φ := pvbsMultiBoundPair (N := N) hn
    ‖φ‖ = 1 ∧ (⟪φ, toEuclideanLin (pvbsTotalNumberMatrix n N) φ⟫_ℂ).re = 2 ∧
      (⟪φ, toEuclideanLin (Hring (fun _ : Fin n => c) (fun _ _ => 1) N).hamiltonian φ⟫_ℂ).re = 1 :=
  by
  let : NeZero N := ⟨by omega⟩; let q : Fin n → ℂ := fun _ => c
  let η : Fin n → Fin n → ℂ := fun _ _ => 1; have hη := isPVBSExchangePhase_one n
  let sp0 : Fin n := ⟨0, by omega⟩; let sp1 : Fin n := ⟨1, by omega⟩
  let s01 := pvbsBoundPairCfg (N := N) sp0 sp1; let s10 := pvbsBoundPairCfg (N := N) sp1 sp0
  let e0 : Fin N := ⟨0, by omega⟩; let e1 : Fin N := ⟨1, by omega⟩
  let eL : Fin N := ⟨N - 1, by omega⟩; let φ := pvbsMultiBoundPair (N := N) hn
  let u : MSpace n N := single s01 1 + single s10 1
  have hne : s01 ≠ s10 := fun h => by
    simpa [s01, s10, pvbsBoundPairCfg, sp0, sp1, e0, Fin.ext_iff] using congrFun h e0
  have hu01 : u s01 = 1 := by simp [u, hne]
  have hu10 : u s10 = 1 := by simp [u, hne.symm]
  have hscale (M : Matrix (Cfg (n + 1) N) (Cfg (n + 1) N) ℂ) :
      ⟪φ, toEuclideanLin M φ⟫_ℂ = 2⁻¹ * ((M *ᵥ u.ofLp) s01 + (M *ᵥ u.ofLp) s10) := by
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by positivity)]; norm_num
    change ⟪((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • u, toEuclideanLin M (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • u)⟫_ℂ = _
    rw [map_smul, inner_smul_left, inner_smul_right,
      show ⟪u, toEuclideanLin M u⟫_ℂ = (M *ᵥ u.ofLp) s01 + (M *ᵥ u.ofLp) s10 by
        simp only [u, inner_add_left, EuclideanSpace.inner_single_left, map_one, one_mul]; rfl]
    linear_combination ((M *ᵥ u.ofLp) s01 + (M *ᵥ u.ofLp) s10) * hsq2
  have hnorm : ‖φ‖ = 1 := by
    have h1 : ⟪φ, φ⟫_ℂ = 1 := by
      have hs := hscale 1
      rw [show toEuclideanLin (1 : Matrix _ _ ℂ) φ = φ by ext σ; change (1 *ᵥ φ.ofLp) σ = φ σ; simp,
        Matrix.one_mulVec] at hs
      change ⟪φ, φ⟫_ℂ = 2⁻¹ * (u s01 + u s10) at hs; rw [hs, hu01, hu10]; norm_num
    rw [inner_self_eq_norm_sq_to_K] at h1
    have hsq : ‖φ‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg φ) two_ne_zero).mp hsq
  have hnum : (⟪φ, toEuclideanLin (pvbsTotalNumberMatrix n N) φ⟫_ℂ).re = 2 := by
    have hcnt (a b : Fin n) : (univ.filter fun x : Fin N => pvbsBoundPairCfg a b x ≠ 0).card = 2 :=
      Finset.card_eq_two.mpr ⟨e0, e1, Fin.ne_of_val_ne (by simp [e0, e1]), by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, e0, e1]
        dsimp only [pvbsBoundPairCfg]; split_ifs with h0 h1
        exacts [iff_of_true (Fin.succ_ne_zero _) (Or.inl h0),
          iff_of_true (Fin.succ_ne_zero _) (Or.inr h1),
          iff_of_false (fun h => h rfl) (not_or.mpr ⟨h0, h1⟩)]⟩
    rw [hscale]; simp only [pvbsTotalNumberMatrix, Matrix.mulVec_diagonal, s01, s10, hcnt, hu01,
      hu10, Nat.cast_ofNat]; norm_num
  have hH (a b : Fin n) (hab : a ≠ b) (hu1 : u (pvbsBoundPairCfg a b) = 1)
      (hu2 : u (pvbsBoundPairCfg b a) = 1) :
      ((Hring q η N).hamiltonian *ᵥ u.ofLp) (pvbsBoundPairCfg a b) = 1 := by
    let s := pvbsBoundPairCfg (N := N) a b
    have hf (k : Fin N) : ((Hring q η N).term k *ᵥ u.ofLp) s = pvbsLocalStep q η (s k)
        (s (cyclicForwardSite k 1)) 1 (u (s ∘ swap k (cyclicForwardSite k 1))) := by
      change toEuclideanLin ((Hring q η N).term k) u s = _
      rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη (by omega), hu1]
    have hfw {k : Fin N} (hk : k.val + 1 < N) : cyclicForwardSite k 1 = ⟨k.val + 1, hk⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hk)
    have hoff {x y : Fin N} (hx : s x ≠ 0) (hy : 2 ≤ y.val) : u (s ∘ swap x y) = 0 := by
      have h1 (p r : Fin n) : s ∘ swap x y ≠ pvbsBoundPairCfg p r := fun h =>
        hx (by simpa [pvbsBoundPairCfg_of_two_le hy] using congrFun h y)
      simp [u, s01, s10, h1]
    rw [Interaction.hamiltonian, Matrix.sum_mulVec, Finset.sum_apply,
      Finset.sum_eq_add e1 eL (Fin.ne_of_val_ne (by dsimp [e1, eL]; omega)) (fun k _ h12 => by
        rw [hf]; by_cases hk0 : k = e0
        · subst hk0; have hsw : s ∘ swap e0 e1 = pvbsBoundPairCfg b a := funext fun x => by
            rw [Function.comp_apply]
            by_cases h0 : x = e0
            · rw [h0, Equiv.swap_apply_left]; rfl
            by_cases h1 : x = e1
            · rw [h1, Equiv.swap_apply_right]; rfl
            have hx : 2 ≤ x.val := by
              have := Fin.val_ne_of_ne h0; have := Fin.val_ne_of_ne h1; dsimp [e0, e1] at *; omega
            rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
            exact (pvbsBoundPairCfg_of_two_le hx).trans (pvbsBoundPairCfg_of_two_le hx).symm
          rw [hfw (by dsimp [e0]; omega), show (⟨e0.val + 1, _⟩ : Fin N) = e1 from rfl, hsw, hu2,
            show s e0 = a.succ from rfl, show s e1 = b.succ from rfl]
          exact pvbsLocalStep_eq_zero_of_rel (Fin.succ_injective n |>.ne hab)
            (by simpa [pvbsMultiExtParam, q] using
              (by have := norm_pos_iff.mpr hc; positivity : ‖c‖ ^ 2 + ‖c‖ ^ 2 ≠ 0))
            (by simp [pvbsMultiExtParam, pvbsMultiExtPhase, q, η])
        · have hk2 : 2 ≤ k.val := by
            have := Fin.val_ne_of_ne hk0; have := Fin.val_ne_of_ne h12.1; dsimp [e0, e1] at *; omega
          have hj2 : 2 ≤ (cyclicForwardSite k 1).val := by
            rw [hfw (by have := Fin.val_ne_of_ne h12.2; dsimp [eL] at this; omega)]; dsimp; omega
          simp [s, pvbsBoundPairCfg_of_two_le hk2, pvbsBoundPairCfg_of_two_le hj2, pvbsLocalStep])
      (by simp) (by simp)]
    have heL2 : 2 ≤ eL.val := by dsimp [eL]; omega
    rw [hf e1, hfw (by dsimp [e1]; omega), show (⟨e1.val + 1, _⟩ : Fin N) = ⟨2, by omega⟩ from rfl,
      hoff (by simp [s, pvbsBoundPairCfg, e1]) le_rfl, show s e1 = b.succ from rfl,
      show s ⟨2, by omega⟩ = 0 from pvbsBoundPairCfg_of_two_le le_rfl,
      hf eL, show cyclicForwardSite eL 1 = e0 from Fin.ext (by simp [cyclicForwardSite, eL, e0,
        show N - 1 + 1 = N by omega]), Equiv.swap_comm eL e0,
      hoff (by simp [s, pvbsBoundPairCfg, e0]) heL2, show s e0 = a.succ from rfl,
      show s eL = 0 from pvbsBoundPairCfg_of_two_le heL2]
    have h2 : (1 + ‖c‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have hd : ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2
    simp only [pvbsLocalStep, Fin.succ_ne_zero, (Fin.succ_ne_zero a).symm, ↓reduceIte,
      pvbsMultiExtParam, Fin.cases_zero, Fin.cases_succ, q, norm_one, one_pow, add_comm (‖c‖ ^ 2) 1,
      h2, Complex.ofReal_one, mul_one, mul_zero, sub_zero]; push_cast; field_simp [hd]; ring
  refine ⟨hnorm, hnum, ?_⟩
  rw [hscale, hH sp0 sp1 (Fin.ne_of_val_ne (by simp [sp0, sp1])) hu01 hu10,
    hH sp1 sp0 (Fin.ne_of_val_ne (by simp [sp0, sp1])) hu10 hu01]; norm_num
/-- Refutation of `H^{ring} ≥ c(‖c‖) 𝒩` for `n ≥ 2`, `N ≥ 3`, `η = 1`, `‖c‖ < 2 - √3` or
`2 + √3 < ‖c‖`. -/
theorem not_linear_number_lower_bound_pvbsMultiRing {N : ℕ} (hn : 2 ≤ n) (hN : 3 ≤ N)
    {c : ℂ} (hc : c ≠ 0) (hmod : ‖c‖ < 2 - Real.sqrt 3 ∨ 2 + Real.sqrt 3 < ‖c‖) :
    haveI : NeZero N := ⟨by omega⟩;
    ¬ ∀ v : MSpace n N, ((‖c‖ - 1) ^ 2 / (1 + ‖c‖ ^ 2)) *
        (⟪v, toEuclideanLin (pvbsTotalNumberMatrix n N) v⟫_ℂ).re ≤
      (⟪v, toEuclideanLin (Hring (fun _ : Fin n => c) (fun _ _ => 1) N).hamiltonian v⟫_ℂ).re := by
  let : NeZero N := ⟨by omega⟩; intro hbound
  obtain ⟨_, hnum, henergy⟩ := pvbsMultiBoundPair_energy hn hN hc
  have h1 := hbound (pvbsMultiBoundPair hn); rw [hnum, henergy] at h1
  have hlt : 1 < 2 * ((‖c‖ - 1) ^ 2 / (1 + ‖c‖ ^ 2)) := by
    rw [← mul_div_assoc, one_lt_div (by positivity)]
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rcases hmod with h | h
    · have h' := pow_lt_pow_left₀ (show Real.sqrt 3 < 2 - ‖c‖ by linarith only [h])
        (Real.sqrt_nonneg 3) two_ne_zero
      linarith only [h', this]
    · have h' := pow_lt_pow_left₀ (show Real.sqrt 3 < ‖c‖ - 2 by linarith only [h])
        (Real.sqrt_nonneg 3) two_ne_zero
      linarith only [h', this]
  linarith only [h1, hlt]
/-- Specialization to two bosonic species (`n = 2`, `η = 1`) at small `0 < λ < 3 - 2√2`. -/
theorem not_linear_number_lower_bound_pvbsMultiRing_two_species {N : ℕ} (hN : 3 ≤ N)
    {lam : ℝ} (hpos : 0 < lam) (hlt : lam < 3 - 2 * Real.sqrt 2) : haveI : NeZero N := ⟨by omega⟩;
    ¬ ∀ v : MSpace 2 N, ((lam - 1) ^ 2 / (1 + lam ^ 2)) *
        (⟪v, toEuclideanLin (pvbsTotalNumberMatrix 2 N) v⟫_ℂ).re ≤
      (⟪v, toEuclideanLin
        (Hring (fun _ : Fin 2 => (lam : ℂ)) (fun _ _ => 1) N).hamiltonian v⟫_ℂ).re := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h1 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 : 1 / 2 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have : Real.sqrt 3 < 2 * Real.sqrt 2 - 1 :=
    (Real.sqrt_lt' (by linarith only [h2])).mpr (by linarith only [hsq, h1])
  have hnorm : ‖(lam : ℂ)‖ = lam := by simp [Real.norm_of_nonneg hpos.le]
  have h := not_linear_number_lower_bound_pvbsMultiRing (n := 2) (N := N) le_rfl hN
    (Complex.ofReal_ne_zero.mpr hpos.ne')
    (Or.inl (hnorm.symm ▸ (by linarith only [hlt, this] : lam < 2 - Real.sqrt 3)))
  rwa [hnorm] at h

/-- Every term of the open multi-species Hamiltonian is positive semidefinite. -/
theorem posSemidef_pvbsMultiOpenInteraction_term (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    (N : ℕ) (k : Fin (N + 1 - 2)) : ((Hopen q η N).term k).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp <|
    Interaction.ofPlaceAlong_term_nonneg _
      (fun _ => (posSemidef_pvbsMultiLocalMatrix q η).nonneg) k

end MPSTensor
