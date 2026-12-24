/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Reblocking.MultiplicityRegularTwoByTwoUnitary

/-!
# Open networks and open rectangles for `L_G^{⊕ r}`

Using the generic four-valent open-network theorem `multRegOpenNet_renorm`, this module
establishes the open-boundary geometry for **every faithful fixed point `U_r = L_G^{⊕ r}`
(`r ≥ 1`)**. The torus and the twisted cylinders are in
`TNLean.PEPS.ParentHamiltonian.Reblocking.MultiplicityRegularTwoByTwoGeometries`.

1. **Subgroup-orbit Gram and subspace factorization for connected open networks (`r ≥ 1`):**
   `multRegOpenNet_subgroup_gram_dim` (`dim Im · |H| = (|G| r)^{|B|}`) and
   `multRegOpenNet_subspace_map` (`U(Im_f) = Im_c ⊗ span{Ω}`).
2. **Open-boundary rectangles (`w, h ≥ 1`, `r ≥ 1`):**
   `multRegOpenRect_renorm`, `finrank_multRegOpenRectBoundaryImage`
   (`dim Im(Ψ^{open}) = |G|^{2(w+h)-1} r^{2(w+h)}`), and
   `exists_multRegTwoByTwoAmbientUnitary_openRect` with full ambient unitarity, coherent sums,
   subspace factorization `Im_f ≃ₗᵢ Im_c ⊗ L_anc`, and dimension factorization.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Observations 6.5–6.6,
Theorems 5.7, 5.9, and 6.9 (`Papers/1001.3807/paper_v3.tex`, lines 1515–1621, 1818–1915, 2027–2076).
See `docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex` and
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix InnerProductSpace ComplexOrder
namespace TNLean.PEPS

section MultiplicityRegularOpenAndCylinder
variable {G P : Type*} [Group G] [Fintype G] {r : ℕ} [NeZero r]

/-- Split a paired coarse boundary configuration `B → (G × Fin r)²` into fine boundary labels via
`eB : B × Fin 2 ≃ FB`. Source: SCP10, Observation 6.6. -/
def multRegSplitBoundary {B FB : Type*} (eB : B × Fin 2 ≃ FB)
    (β : B → (G × Fin r) × (G × Fin r)) (fb : FB) : G × Fin r :=
  let p := eB.symm fb; if p.2 = 0 then (β p.1).1 else (β p.1).2

/-- Relative `G`-invariant surplus label `((a₁, k₁), (a₂, k₂)) ↦ (a₁⁻¹ a₂, k₂)` on each coarse
open boundary leg. Source: SCP10, Observation 6.6. -/
def multRegBoundarySurplus {B : Type*} (β : B → (G × Fin r) × (G × Fin r)) (b : B) : G × Fin r :=
  ((β b).1.1⁻¹ * (β b).2.1, (β b).2.2)

omit [NeZero r] in
private theorem multRegOpenNetState_inner [DecidableEq G] [Fintype P]
    {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype B]
    (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (tw : E → G)
    (a : (Fin 4 → G × Fin r) → P → ℂ) (c : ℝ)
    (hlocal : ∀ η θ : Fin 4 → G × Fin r, (∑ s : P, star (a η s) * a θ s) =
      ((c : ℂ) / (Fintype.card G : ℂ)) *
        ∑ g : G, if η = (fun i ↦ multRegAct g (θ i)) then 1 else 0)
    (β₁ β₂ : B → G × Fin r) :
    ⟪multRegOpenNetState leg tw a β₁, multRegOpenNetState leg tw a β₂⟫_ℂ =
      (((c / (Fintype.card G : ℝ)) ^ Fintype.card V *
          ((Fintype.card G : ℝ) * (r : ℝ)) ^ Fintype.card E : ℝ) : ℂ) *
        ∑ q : V → G,
          if (∀ e : E, tw e * q (leg (Sum.inl (e, false))).1 =
                q (leg (Sum.inl (e, true))).1 * tw e) ∧
              (∀ b : B, β₁ b = multRegAct (q (leg (Sum.inr b)).1) (β₂ b)) then 1 else 0 := by
  classical
  let instS : SMul G (G × Fin r) := ⟨multRegAct⟩
  let Q (q : V → G) : Prop :=
    (∀ e : E, tw e * q (leg (Sum.inl (e, false))).1 = q (leg (Sum.inl (e, true))).1 * tw e) ∧
    (∀ b : B, β₁ b = multRegAct (q (leg (Sum.inr b)).1) (β₂ b))
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change (∑ σ : V → P, star (∑ η₁ : E → G × Fin r,
      ∏ v : V, a (openLegConfig leg tw η₁ β₁ v) (σ v)) *
      (∑ η₂ : E → G × Fin r, ∏ v : V, a (openLegConfig leg tw η₂ β₂ v) (σ v))) = _
  simp_rw [star_sum, star_prod, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ (α := V → P))]
  have hprod (η₁ η₂ : E → G × Fin r) :
      (∑ σ : V → P, (∏ v : V, star (a (openLegConfig leg tw η₁ β₁ v) (σ v))) *
          ∏ v : V, a (openLegConfig leg tw η₂ β₂ v) (σ v)) =
        ((c : ℂ) / (Fintype.card G : ℂ)) ^ Fintype.card V *
          ∑ q : V → G, if (η₁ = fun e ↦ multRegAct (q (leg (Sum.inl (e, false))).1) (η₂ e)) ∧ Q q
            then 1 else 0 := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum fun (v : V) (s : P) ↦
      star (a (openLegConfig leg tw η₁ β₁ v) s) * a (openLegConfig leg tw η₂ β₂ v) s).symm]
    simp_rw [hlocal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.prod_sum, Fintype.prod_boole, funext_iff]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ if_congr ⟨fun h ↦ ?_, fun ⟨hη, htw, hb⟩ v j ↦ ?_⟩
      rfl rfl
    · have hf (e : E) : η₁ e = multRegAct (q (leg (Sum.inl (e, false))).1) (η₂ e) := by
        simpa [openLegConfig] using h (leg (Sum.inl (e, false))).1 (leg (Sum.inl (e, false))).2
      refine ⟨hf, fun e ↦ ?_, fun b ↦ by
        simpa [openLegConfig] using h (leg (Sum.inr b)).1 (leg (Sum.inr b)).2⟩
      have ht : multRegAct (tw e) (η₁ e) =
          multRegAct (q (leg (Sum.inl (e, true))).1) (multRegAct (tw e) (η₂ e)) := by
        simpa [openLegConfig, HSMul.hSMul, SMul.smul, instS] using
          h (leg (Sum.inl (e, true))).1 (leg (Sum.inl (e, true))).2
      rw [hf e] at ht
      exact mul_right_cancel (by simpa [multRegAct, mul_assoc] using congrArg Prod.fst ht)
    · have hleg := Equiv.apply_symm_apply leg (v, j)
      cases hx : leg.symm (v, j) with
      | inl eb =>
        rcases eb with ⟨e, b⟩; have hv : (leg (Sum.inl (e, b))).1 = v := by rw [← hx, hleg]
        cases b
        · simp [openLegConfig, hx, hη, hv]
        · simp only [openLegConfig, hx, HSMul.hSMul, SMul.smul, instS, hη, multRegAct,
            ← mul_assoc, htw e, hv]
      | inr b => simp [openLegConfig, hx, hb b, show (leg (Sum.inr b)).1 = v by rw [← hx, hleg]]
  simp_rw [hprod, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum : (∑ η₂ : E → G × Fin r, ∑ η₁ : E → G × Fin r, ∑ q : V → G,
        if (η₁ = fun e ↦ multRegAct (q (leg (Sum.inl (e, false))).1) (η₂ e)) ∧ Q q
        then (1 : ℂ) else 0) =
      ((Fintype.card G : ℂ) * (r : ℂ)) ^ Fintype.card E * ∑ q : V → G, if Q q then 1 else 0 := by
    calc
      _ = ∑ η₂ : E → G × Fin r, ∑ q : V → G, ∑ η₁ : E → G × Fin r,
            if (η₁ = fun e ↦ multRegAct (q (leg (Sum.inl (e, false))).1) (η₂ e)) ∧ Q q
            then (1 : ℂ) else 0 := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ _η₂ : E → G × Fin r, ∑ q : V → G, if Q q then 1 else 0 :=
          Finset.sum_congr rfl fun η₂ _ ↦ Finset.sum_congr rfl fun q _ ↦ by
            rw [Finset.sum_eq_single (fun e ↦ multRegAct (q (leg (Sum.inl (e, false))).1) (η₂ e))]
            · simp only [true_and]
            · exact fun _ _ hne ↦ ite_eq_right fun hc ↦ (hne hc.1).elim
            · exact fun h ↦ (h (Finset.mem_univ _)).elim
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul]
  rw [hsum]; simp only [Q, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_natCast]; ring

/-- Subgroup-orbit Gram and boundary-image dimension theorem for connected open four-valent
`L_G^{⊕ r}` networks (`r ≥ 1`): nonvanishing, `H`-invariance, and
`dim Im · |H| = (|G| r)^{|B|}`. Source: SCP10, Observations 6.5–6.6 and Theorem 6.9. -/
theorem multRegOpenNet_subgroup_gram_dim [Fintype P]
    {V E B : Type*} [Fintype V] [Fintype E] [DecidableEq E] [Fintype B] [Nonempty B]
    (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (tw : E → G) (a : (Fin 4 → G × Fin r) → P → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a))
    (H : Subgroup G) [Fintype H] (v₀ : V)
    (hconst : ∀ q : V → G,
      (∀ e : E, tw e * q (leg (Sum.inl (e, false))).1 = q (leg (Sum.inl (e, true))).1 * tw e) ↔
        q = (fun _ ↦ q v₀) ∧ q v₀ ∈ H) :
    (∀ β, multRegOpenNetState leg tw a β ≠ 0) ∧
    (∀ (k : G), k ∈ H → ∀ β : B → G × Fin r,
      multRegOpenNetState leg tw a (fun b ↦ multRegAct k (β b)) =
        multRegOpenNetState leg tw a β) ∧
    Module.finrank ℂ (Submodule.span ℂ (Set.range (multRegOpenNetState leg tw a))) *
        Fintype.card H = (Fintype.card G * r) ^ Fintype.card B := by
  classical
  obtain ⟨c, hc, hlocal⟩ := exists_multRegSiteGram ha
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  let α : ℝ := (c / (Fintype.card G : ℝ)) ^ Fintype.card V *
    ((Fintype.card G : ℝ) * (r : ℝ)) ^ Fintype.card E
  have hα : 0 < α := by positivity
  let v := multRegOpenNetState leg tw a
  have hgram (β₁ β₂ : B → G × Fin r) :
      ⟪v β₁, v β₂⟫_ℂ = (α : ℂ) * ∑ k : H,
        if β₁ = (fun b ↦ multRegAct (k : G) (β₂ b)) then 1 else 0 := by
    rw [multRegOpenNetState_inner _ _ _ c hlocal]; congr 1; simp_rw [hconst]
    let emb : H → (V → G) := fun k _ ↦ (k : G)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext (congrFun h v₀)]
      exact Finset.sum_congr rfl fun k _ ↦ if_congr
        ⟨fun ⟨_, hb⟩ ↦ funext fun b ↦ by simpa [emb] using hb b,
         fun hb ↦ ⟨⟨rfl, k.property⟩, fun b ↦ by simpa [emb] using congrFun hb b⟩⟩ rfl rfl
    · exact fun q _ hq ↦ ite_eq_right fun ⟨⟨hcq, hkH⟩, _⟩ ↦
        hq (Finset.mem_image.mpr ⟨⟨q v₀, hkH⟩, Finset.mem_univ _, hcq.symm⟩)
  have hfree (k : H) (β : B → G × Fin r) :
      (fun b ↦ multRegAct (k : G) (β b)) = β ↔ k = 1 :=
    ⟨fun h ↦ by
      obtain ⟨b₀⟩ := ‹Nonempty B›
      exact Subtype.ext (mul_right_cancel
        (show (k : G) * (β b₀).1 = 1 * (β b₀).1 by
          simpa [multRegAct] using congrArg Prod.fst (congrFun h b₀))),
     fun hk ↦ funext fun b ↦ by simp [hk, multRegAct]⟩
  have hnorm (β : B → G × Fin r) : ⟪v β, v β⟫_ℂ = (α : ℂ) := by
    rw [hgram, Finset.sum_eq_single (1 : H)]
    · simp [multRegAct]
    · exact fun k _ hk ↦ ite_eq_right fun heq ↦ (hk ((hfree k β).mp heq.symm)).elim
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hinv (k : H) (β : B → G × Fin r) : v (fun b ↦ multRegAct (k : G) (β b)) = v β := by
    have hinner : ⟪v (fun b ↦ multRegAct (k : G) (β b)), v β⟫_ℂ = (α : ℂ) := by
      rw [hgram, Finset.sum_eq_single k]
      · simp
      · exact fun k' _ hk' ↦ ite_eq_right fun heq ↦ (hk' (inv_mul_eq_one.mp
          ((hfree (k⁻¹ * k') β).mp (funext fun b ↦ by
            have hb := congrFun heq b
            exact Prod.ext (by
              have h1 := congrArg Prod.fst hb
              simpa only [multRegAct, Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc,
                inv_mul_cancel_left] using
                congrArg ((k : G)⁻¹ * ·) h1.symm) rfl))).symm).elim
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp <| by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
        inner_sub_right, hnorm, hnorm, hinner, ← inner_conj_symm (v β), hinner]; simp))
  let s : Setoid (B → G × Fin r) :=
    ⟨fun β₁ β₂ ↦ ∃ k : H, β₁ = fun b ↦ multRegAct (k : G) (β₂ b),
     ⟨fun _ ↦ ⟨1, funext fun _ ↦ by simp [multRegAct]⟩,
      fun ⟨k, hk⟩ ↦ ⟨k⁻¹, funext fun b ↦ by rw [hk]; simp [multRegAct]⟩,
      fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ ⟨k₁ * k₂, funext fun b ↦ by
        rw [h₁, h₂]; simp [multRegAct, mul_assoc]⟩⟩⟩
  let Q := Quotient s
  let w : Q → EuclideanSpace ℂ (V → P) := fun q ↦ (Real.sqrt α : ℂ)⁻¹ • v q.out
  have hortho : Orthonormal ℂ w := orthonormal_iff_ite.mpr fun q₁ q₂ ↦ by
    simp only [w, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
    by_cases hq : q₁ = q₂
    · subst hq; simp only [hnorm, ↓reduceIte]
      simpa [mul_assoc] using (show ((Real.sqrt α : ℂ)⁻¹ * (Real.sqrt α : ℂ)⁻¹) * (α : ℂ) = 1 by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hα.le,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα.ne')])
    · rw [ite_eq_right fun hc ↦ (hq hc).elim, hgram, Finset.sum_eq_zero, mul_zero, mul_zero,
        mul_zero]
      exact fun k _ ↦ ite_eq_right fun heq ↦ (hq <| by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound ⟨k, heq⟩).elim
  have hspan : Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range w) :=
    le_antisymm (Submodule.span_le.mpr fun _ ⟨β, hβ⟩ ↦ hβ ▸ by
      obtain ⟨k, hk⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk s β))
      rw [show v β = (Real.sqrt α : ℂ) • w (Quotient.mk s β) by
        simp only [w, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_ne_zero'.mpr hα)), one_smul]
        exact (by rw [hk, hinv] : v (Quotient.mk s β).out = v β).symm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Quotient.mk s β, rfl⟩))
      (Submodule.span_le.mpr fun _ ⟨q, hq⟩ ↦ hq ▸ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨q.out, rfl⟩))
  have hcard : Fintype.card Q * Fintype.card H = (Fintype.card G * r) ^ Fintype.card B := by
    let key (β : B → G × Fin r) : H := (Quotient.exact (Quotient.out_eq (Quotient.mk s β))).choose⁻¹
    have hkey (β : B → G × Fin r) : (fun b ↦ multRegAct (key β : G) ((Quotient.mk s β).out b)) =
        β := by
      let k₀ : H := (Quotient.exact (Quotient.out_eq (Quotient.mk s β))).choose
      have hk₀ : (Quotient.mk s β).out = fun b ↦ multRegAct (k₀ : G) (β b) :=
        (Quotient.exact (Quotient.out_eq (Quotient.mk s β))).choose_spec
      funext b; change multRegAct (k₀⁻¹ : G) ((Quotient.mk s β).out b) = β b
      rw [hk₀]; simp [multRegAct]
    let E : Q × H ≃ (B → G × Fin r) :=
      ⟨fun p b ↦ multRegAct (p.2 : G) (p.1.out b), fun β ↦ (Quotient.mk s β, key β),
       fun ⟨q, k⟩ ↦ by
        have hmk : Quotient.mk s (fun b ↦ multRegAct (k : G) (q.out b)) = q :=
          (Quotient.sound (s := s) ⟨k, rfl⟩).trans (Quotient.out_eq q)
        have hk := hkey (fun b ↦ multRegAct (k : G) (q.out b)); rw [hmk] at hk
        exact Prod.ext hmk (inv_mul_eq_one.mp ((hfree (k⁻¹ * key _) q.out).mp (funext fun b ↦ by
          have hb := congrFun hk b
          exact Prod.ext (by
            have h1 := congrArg Prod.fst hb
            simpa [multRegAct, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using
              congrArg ((k : G)⁻¹ * ·) h1) rfl))).symm, hkey⟩
    rw [← Fintype.card_prod, Fintype.card_congr E, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin]
  exact ⟨fun β h0 ↦ (Complex.ofReal_ne_zero.mpr hα.ne') (by simpa [v, h0] using (hnorm β).symm),
    fun k hk β ↦ hinv ⟨k, hk⟩ β, by
    rw [hspan, finrank_span_eq_card hortho.linearIndependent, hcard]⟩

omit [Fintype G] [NeZero r] in
/-- Image of the fine boundary span under a factorizing ambient unitary equals the tensor product
of the coarse boundary span and the ancilla span for any `r ≥ 1`. SCP10, Obs. 6.5–6.6. -/
theorem multRegOpenNet_subspace_map {B ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    (U : EuclideanSpace ℂ γ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ))
    (ψf : (B → (G × Fin r) × (G × Fin r)) → EuclideanSpace ℂ γ)
    (ψc : (B → G × Fin r) → EuclideanSpace ℂ ι) (Ω : (B → G × Fin r) → EuclideanSpace ℂ κ)
    {R : ℝ} (hR : 0 < R)
    (hstep : ∀ β, U (ψf β) = (R : ℂ) •
      physicalStateProduct (ψc (Prod.fst ∘ β)) (Ω (multRegBoundarySurplus β))) :
    Submodule.map U.toLinearMap (Submodule.span ℂ (Set.range ψf)) =
      physicalSubspaceProduct (Submodule.span ℂ (Set.range ψc))
        (Submodule.span ℂ (Set.range Ω)) := by
  rw [Submodule.map_span, ← Set.range_comp, physicalSubspaceProduct_span_range]
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨β, hβ⟩ ↦ hβ ▸ ?_)
    (Submodule.span_le.mpr fun _ ⟨⟨β₁, δ⟩, h⟩ ↦ h ▸ ?_)
  · change U (ψf β) ∈ _; rw [hstep β]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(Prod.fst ∘ β, multRegBoundarySurplus β), rfl⟩)
  · change physicalStateProduct (ψc β₁) (Ω δ) ∈ _
    let β : B → (G × Fin r) × (G × Fin r) := fun b ↦ (β₁ b, ((β₁ b).1 * (δ b).1, (δ b).2))
    rw [show physicalStateProduct (ψc β₁) (Ω δ) = (R : ℂ)⁻¹ • U (ψf β) by
      rw [hstep β, show Prod.fst ∘ β = β₁ from rfl,
        show multRegBoundarySurplus β = δ from funext fun b ↦ by simp [multRegBoundarySurplus, β],
        smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'), one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)

/-- Deterministic open-rectangle `2 × 2` ambient unitary renormalization for `L_G^{⊕ r}`
(`w, h ≥ 1`, `r ≥ 1`). Source: SCP10, Observations 6.5–6.6. -/
theorem multRegOpenRect_renorm [Fintype P] [DecidableEq P]
    {w h : ℕ} [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ) (ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P))
    (c : ℝ) (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ)
    (hU : (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) * multRegTwoByTwoBlockMatrix a =
      (Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ) ^ 4 * c ^ 3) : ℂ) •
        multRegTwoByTwoEmbeddedSurplusMatrix a ι)
    (β : OpenRectBoundary w h → (G × Fin r) × (G × Fin r)) :
    openNetRenormUnitary (openRectTilingEquiv w h) Uloc
      (multRegOpenNetState (openRectLegEquiv (w * 2) (h * 2)) (fun _ ↦ 1) a
        (multRegSplitBoundary (openRectFineBoundaryEquiv w h) β)) =
      (multRegOpenNetScale G r (OpenRectVertex w h) (OpenRectInteriorBond w h) c : ℂ) •
        physicalStateProduct
          (multRegOpenNetState (openRectLegEquiv w h) (fun _ ↦ 1) a (Prod.fst ∘ β))
          (multRegOpenNetEmbeddedAncilla (openRectLegEquiv w h) ι
            (multRegBoundarySurplus β)) := by
  have hc0 : kitaevCornerEquiv 0 = (1, 1) := rfl; have hc1 : kitaevCornerEquiv 1 = (1, 0) := rfl
  have hc2 : kitaevCornerEquiv 2 = (0, 0) := rfl; have hc3 : kitaevCornerEquiv 3 = (0, 1) := rfl
  refine multRegOpenNet_renorm (openRectLegEquiv w h) (openRectLegEquiv (w * 2) (h * 2))
    (openRectTilingEquiv w h) (openRectFineBondEquiv w h) (fun _ ↦ 1) (fun _ ↦ 1) a ι c Uloc hU β _
    fun η xint ⟨x, y⟩ k j ↦ ?_
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl
  all_goals
    simp only [twoByTwoSiteLegs, openRectTilingEquiv, finProdFinEquiv, openLegConfig,
      openRectLegEquiv, hc0, hc1, hc2, hc3, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, Equiv.prodProdProdComm_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      Prod.map_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, HSMul.hSMul, SMul.smul, multRegAct, multRegPairAct, one_mul]
    split_ifs <;> try omega
    all_goals
      simp only [openNetBondPackEquiv, openRectFineBondEquiv, openRectFineBoundaryEquiv,
        multRegSplitBoundary, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fin.isValue]
      split_ifs <;> try omega
      all_goals
        simp only [Fin.ext_iff, Fin.val_zero]
        (try split_ifs) <;> first
          | omega
          | (apply congrArg (fun p : OpenRectVertex w h ↦ xint p _);
              exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
          | (first
              | apply congrArg (fun e : OpenRectInteriorBond w h ↦ (η e).1)
              | apply congrArg (fun e : OpenRectInteriorBond w h ↦ (η e).2)
              | apply congrArg (fun b : OpenRectBoundary w h ↦ (β b).1)
              | apply congrArg (fun b : OpenRectBoundary w h ↦ (β b).2)
             simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
             first | exact ⟨by omega, by omega⟩ | omega)

/-- Boundary-to-bulk physical image of the `w × h` open-rectangle `L_G^{⊕ r}` PEPS. SCP10. -/
def multRegOpenRectBoundaryImage (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (OpenRectVertex w h → P)) :=
  Submodule.span ℂ (Set.range (multRegOpenNetState (openRectLegEquiv w h) (fun _ ↦ 1) a))

private theorem multRegOpenRect_gram_and_dim [Fintype P] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    (∀ β, multRegOpenNetState (openRectLegEquiv w h) (fun _ ↦ 1) a β ≠ 0) ∧
    (∀ (g : G) (β : OpenRectBoundary w h → G × Fin r),
      multRegOpenNetState (openRectLegEquiv w h) (fun _ ↦ 1) a (fun b ↦ multRegAct g (β b)) =
        multRegOpenNetState (openRectLegEquiv w h) (fun _ ↦ 1) a β) ∧
    Module.finrank ℂ (multRegOpenRectBoundaryImage w h a) =
      Fintype.card G ^ (2 * (w + h) - 1) * r ^ (2 * (w + h)) := by
  classical
  have hw := NeZero.pos w; have hh := NeZero.pos h
  have : Nonempty (OpenRectBoundary w h) := ⟨Sum.inl ⟨0, hw⟩⟩
  obtain ⟨hne, hinv, hdim⟩ := multRegOpenNet_subgroup_gram_dim (openRectLegEquiv w h)
    (fun _ ↦ (1 : G)) a ha (⊤ : Subgroup G) (⟨0, hw⟩, ⟨0, hh⟩) fun q ↦ ⟨fun hq ↦ ⟨by
      have hy0 (y : ℕ) (hy : y < h) : q (⟨0, hw⟩, ⟨y, hy⟩) = q (⟨0, hw⟩, ⟨0, hh⟩) := by
        induction y with
        | zero => rfl
        | succ n ih =>
          have hs : q (⟨0, hw⟩, ⟨n, by omega⟩) = q (⟨0, hw⟩, ⟨n + 1, hy⟩) := by
            simpa only [Fin.mk_zero', openRectLegEquiv, Fin.isValue, Fin.val_pos_iff,
              Equiv.coe_fn_mk, one_mul, mul_one] using hq (Sum.inr (⟨0, hw⟩, ⟨n, by omega⟩))
          exact hs.symm.trans (ih (by omega))
      have hxy (x : ℕ) (hx : x < w) (y : Fin h) : q (⟨x, hx⟩, y) = q (⟨0, hw⟩, y) := by
        induction x with
        | zero => rfl
        | succ n ih =>
          have hs : q (⟨n, by omega⟩, y) = q (⟨n + 1, hx⟩, y) := by
            simpa [openRectLegEquiv] using hq (Sum.inl (⟨n, by omega⟩, y))
          exact hs.symm.trans (ih (by omega))
      funext ⟨x, y⟩; exact (hxy x.val x.isLt y).trans (hy0 y.val y.isLt), trivial⟩,
      fun ⟨hq, _⟩ _ ↦ by rw [hq]; simp⟩
  have hB : Fintype.card (OpenRectBoundary w h) = 2 * (w + h) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have htop : Fintype.card (⊤ : Subgroup G) = Fintype.card G :=
    Fintype.card_congr (Equiv.ofBijective (fun k : (⊤ : Subgroup G) ↦ (k : G))
      ⟨fun _ _ h ↦ Subtype.ext h, fun g ↦ ⟨⟨g, trivial⟩, rfl⟩⟩)
  rw [hB, htop, mul_pow, show Fintype.card G ^ (2 * (w + h)) * r ^ (2 * (w + h)) =
      (Fintype.card G ^ (2 * (w + h) - 1) * r ^ (2 * (w + h))) * Fintype.card G by
      rw [mul_right_comm, ← pow_succ]; congr 2; omega] at hdim
  exact ⟨hne, fun g β ↦ hinv g trivial β, Nat.eq_of_mul_eq_mul_right Fintype.card_pos hdim⟩

/-- The `w × h` open-rectangle boundary-to-bulk physical image has exact dimension
`|G|^{2(w+h) - 1} r^{2(w+h)}` for all `w, h ≥ 1`, `r ≥ 1`. Source: SCP10, Obs. 6.6 & Thm. 6.9. -/
theorem finrank_multRegOpenRectBoundaryImage [Fintype P] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    Module.finrank ℂ (multRegOpenRectBoundaryImage w h a) =
      Fintype.card G ^ (2 * (w + h) - 1) * r ^ (2 * (w + h)) :=
  (multRegOpenRect_gram_and_dim w h a ha).2.2

/-- **Open-rectangle `2 × 2` ambient unitary RG for `L_G^{⊕ r}` (`w, h ≥ 1`, `r ≥ 1`):**
the local block unitary `Uloc ∈ U(P^4)` induces a unitary depth-1 matrix `Uamb = ⨂_v Uloc`
extracting `(r |G|)`-dimensional interior Bell pairs and an orthonormal `(r |G|)^{2 (w + h)}`-dim
boundary surplus subspace, mapping every state, coherent sum, and full boundary image
`Im_f ≃ₗᵢ Im_c ⊗ L_anc`. Source: SCP10, Observations 6.5–6.6. -/
theorem exists_multRegTwoByTwoAmbientUnitary_openRect [Fintype P] [DecidableEq P]
    {w h : ℕ} [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    let Imf := multRegOpenRectBoundaryImage (w * 2) (h * 2) a
    let Imc := multRegOpenRectBoundaryImage w h a
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ,
        let Uamb := openNetAmbientMatrix (P := P) (openRectTilingEquiv w h)
          (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)
        let Urect := openNetRenormUnitary (openRectTilingEquiv w h) Uloc
        let Ωrect := multRegOpenNetEmbeddedAncilla (openRectLegEquiv w h) ι
        let Lanc := Submodule.span ℂ (Set.range Ωrect)
        let Rrect := multRegOpenNetScale G r (OpenRectVertex w h) (OpenRectInteriorBond w h) c
        (Uambᴴ * Uamb = 1 ∧ Uamb * Uambᴴ = 1) ∧ Orthonormal ℂ Ωrect ∧
          (∀ β : OpenRectBoundary w h → (G × Fin r) × (G × Fin r),
            let ψf := multRegOpenNetState (openRectLegEquiv (w * 2) (h * 2)) (fun _ ↦ 1) a
              (multRegSplitBoundary (openRectFineBoundaryEquiv w h) β)
            let ψc := multRegOpenNetState (openRectLegEquiv w h) (fun _ ↦ 1) a (Prod.fst ∘ β)
            let δ := multRegBoundarySurplus β
            ψf ≠ 0 ∧ ψc ≠ 0 ∧
              Urect ψf = (Rrect : ℂ) • physicalStateProduct ψc (Ωrect δ) ∧
              Urect.symm (physicalStateProduct ψc (Ωrect δ)) = (Rrect : ℂ)⁻¹ • ψf ∧
              Urect ((‖ψf‖ : ℂ)⁻¹ • ψf) = physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) (Ωrect δ) ∧
              Urect.symm (physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) (Ωrect δ)) =
                (‖ψf‖ : ℂ)⁻¹ • ψf ∧
              ∀ g : G, multRegBoundarySurplus (fun b ↦ multRegPairAct g (β b)) = δ) ∧
          (∀ z : (OpenRectBoundary w h → (G × Fin r) × (G × Fin r)) → ℂ,
            Urect (∑ β, z β • multRegOpenNetState (openRectLegEquiv (w * 2) (h * 2)) (fun _ ↦ 1) a
              (multRegSplitBoundary (openRectFineBoundaryEquiv w h) β)) =
            (Rrect : ℂ) • ∑ β, z β • physicalStateProduct
              (multRegOpenNetState (openRectLegEquiv w h) (fun _ ↦ 1) a (Prod.fst ∘ β))
              (Ωrect (multRegBoundarySurplus β))) ∧
          Submodule.map Urect.toLinearMap Imf = physicalSubspaceProduct Imc Lanc ∧
          (∃ Φ : Imf ≃ₗᵢ[ℂ] physicalSubspaceProduct Imc Lanc, ∀ x : Imf, (Φ x).val = Urect x.val) ∧
          Module.finrank ℂ Imf = Fintype.card G ^ (4 * (w + h) - 1) * r ^ (4 * (w + h)) ∧
          Module.finrank ℂ Imc = Fintype.card G ^ (2 * (w + h) - 1) * r ^ (2 * (w + h)) ∧
          Module.finrank ℂ Lanc = (Fintype.card G * r) ^ (2 * (w + h)) ∧
          Module.finrank ℂ Imf = Module.finrank ℂ Imc * Module.finrank ℂ Lanc := by
  classical
  dsimp only
  let ι := multRegSurplusAncillaEmb ha
  obtain ⟨c, hc, Uloc, hU, _⟩ := exists_localMultRegTwoByTwoAmbientUnitary a ha ι
  have hUamb := openNetAmbientMatrix_mem_unitaryGroup (P := P) (openRectTilingEquiv w h) Uloc
  have hOR : Orthonormal ℂ (multRegOpenNetEmbeddedAncilla (openRectLegEquiv w h) ι) :=
    orthonormal_iff_ite.mpr (multRegOpenNetEmbeddedAncilla_inner _ ι)
  have hRpos := multRegOpenNetScale_pos (G := G) (r := r)
    (V := OpenRectVertex w h) (E := OpenRectInteriorBond w h) hc
  obtain ⟨hne_c, _, hdim_c⟩ := multRegOpenRect_gram_and_dim w h a ha
  obtain ⟨hne_f, _, hdim_f⟩ := multRegOpenRect_gram_and_dim (w * 2) (h * 2) a ha
  have hstep (β) := multRegOpenRect_renorm (w := w) (h := h) a ι c Uloc hU β
  have hrange : Set.range (fun β ↦ multRegOpenNetState (openRectLegEquiv (w * 2) (h * 2))
        (fun _ ↦ 1) a (multRegSplitBoundary (openRectFineBoundaryEquiv w h) β)) =
      Set.range (multRegOpenNetState (openRectLegEquiv (w * 2) (h * 2)) (fun _ ↦ 1) a) := by
    ext ψ; refine ⟨fun ⟨β, hβ⟩ ↦ ⟨_, hβ⟩, fun ⟨βf, hβf⟩ ↦ ⟨fun e ↦
      (βf (openRectFineBoundaryEquiv w h (e, 0)), βf (openRectFineBoundaryEquiv w h (e, 1))), ?_⟩⟩
    rw [← hβf]; dsimp only; congr 1; funext b
    obtain ⟨⟨e, k⟩, rfl⟩ := (openRectFineBoundaryEquiv w h).surjective b
    fin_cases k <;> simp [multRegSplitBoundary]
  have hmap : Submodule.map (openNetRenormUnitary (openRectTilingEquiv w h) Uloc).toLinearMap
        (multRegOpenRectBoundaryImage (w * 2) (h * 2) a) =
      physicalSubspaceProduct (multRegOpenRectBoundaryImage w h a)
        (Submodule.span ℂ
          (Set.range (multRegOpenNetEmbeddedAncilla (openRectLegEquiv w h) ι))) := by
    rw [multRegOpenRectBoundaryImage, ← hrange]
    exact multRegOpenNet_subspace_map _ _ _ _ hRpos hstep
  refine ⟨c, hc, ι, Uloc,
    ⟨by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUamb,
     by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUamb⟩,
    hOR, fun β ↦ ?_, fun z ↦ ?_, hmap,
    ⟨submoduleIsometryEquiv (openNetRenormUnitary (openRectTilingEquiv w h) Uloc) _ _ hmap,
      fun _ ↦ rfl⟩,
    by simpa only [show 2 * (w * 2 + h * 2) = 4 * (w + h) by omega] using hdim_f, hdim_c,
    by rw [finrank_span_eq_card hOR.linearIndependent, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin]; congr 1; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
    by rw [(submoduleIsometryEquiv (openNetRenormUnitary (openRectTilingEquiv w h) Uloc)
        _ _ hmap).toLinearEquiv.finrank_eq, finrank_physicalSubspaceProduct]⟩
  · have hfwd := hstep β
    have hnorm := LinearIsometry.normalized_physicalStateProduct
      (openNetRenormUnitary (openRectTilingEquiv w h) Uloc).toLinearIsometry _ _ _ hRpos
      (hOR.1 _) hfwd
    refine ⟨hne_f _, hne_c _, hfwd,
      (openNetRenormUnitary (openRectTilingEquiv w h) Uloc).injective ?_, hnorm,
      (openNetRenormUnitary (openRectTilingEquiv w h) Uloc).injective ?_,
      fun g ↦ funext fun e ↦ Prod.ext (by simp [multRegBoundarySurplus, multRegPairAct,
        multRegAct, mul_inv_rev, mul_assoc]) rfl⟩
    · rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hfwd, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), one_smul]
    · rw [LinearIsometryEquiv.apply_symm_apply]; exact hnorm.symm
  · rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [map_smul, hstep β, smul_comm]

end MultiplicityRegularOpenAndCylinder
end TNLean.PEPS
