/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.FiniteKroneckerProduct
public import QICLean.Analysis.FunctionalCalculus.FiniteKroneckerPowers
public import QICLean.Algebra.Kronecker.PiKronecker
public import TNLean.MPS.FundamentalTheorem.OperatorGroup.DomainWallString

/-!
# Exchange of domain-wall strings and of their left endpoints

Garre-Rubio and Schuch (arXiv:2405.00439, Section III.F, `Papers/2405.00439/MPU-DW.tex` lines
1427--1672, and Section IV.B, lines 1934--2005) compare nested and crossed products of domain-wall
string operators `O^{[i,j]}` on a symmetry-broken ground state `|ψ_A⟩`.

This module develops the endpoint-agnostic exchange engine for `MPOTensor.stringOperator` on a
periodic chain with four domain walls (`MPOTensor.nestedWallCoeff`), and specializes it to the
two-block (`ℤ₂`) string operators `wallString`:

* **Two strings** (`signphysop`, lines 1667--1672): for `i₂ < i₁ < j₁ < j₂`, the two orders differ
  by `c_{AB} c_{BA}`.
* **Two left endpoints** (`eq:z2int`, lines 1427--1659): gluing `O^{[j]}_x`, `O^{[i]}_y` (`j < i`)
  with right endpoints at `r₁`, `r₂ > i` gives
  `O^{[j,r₁]} O^{[i,r₂]} |ψ_A⟩ = c_{AB} O^{[i,r₁]} O^{[j,r₂]} |ψ_A⟩` for both orders of `r₁, r₂`.

The finite-group strings of Section IV.B delegate to the same engine in `DomainWallStringGroup`.
Open-leg half-chain exchange (`eq:z2int`, `DWstat`) and gluing recovery are in
`DomainWallHalfChain` and `DomainWallHalfChainStatistics` (resolving
`docs/paper-gaps/gs24_domain_wall_half_string_gluing.tex`).

**Local fix (nondegenerate domain walls, blocked local action):** the results of this module are
stated for `IsDomainWallAction`, whose walls and phase are nonzero and whose local relation holds
against regions longer than a buffer, so the regions between the walls are long; documented in
`docs/paper-gaps/gs24_domain_wall_nondegenerate.tex`.

**Scope restriction (truncations acting as domain-wall strings):** for
`MPOTensor.GroupFamily.BlockActionData.star_dotProduct_groupCommutator_mulVec_mpv_of_wallString`
and `MPOTensor.GroupFamily.BlockActionData.star_dotProduct_groupCommutator_mulVec_mpv_eq_omega`,
the detection is proved for unitaries `U₁`, `U₂` with
`U₂ U₁ |ψ_A⟩ = O^{[i₂,j₂]} O^{[i₁,j₁]} |ψ_A⟩` and `U₁ U₂ |ψ_A⟩ = O^{[i₁,j₁]} O^{[i₂,j₂]} |ψ_A⟩`,
not for the circuit truncations of the source. For an arbitrary circuit truncation the printed
claim fails: two truncations of the on-site symmetry `X^{⊗N}` dressed by `Z` at one endpoint give
`-1` although the anomaly is trivial (`Matrix.groupCommutator_dressed_onSiteTruncation_pauliX`).
Documented in `docs/paper-gaps/gs24_truncation_detector_endpoint_dependence.tex`.

## References
- [arXiv:2405.00439](https://arxiv.org/abs/2405.00439) -- Garre-Rubio, Schuch,
  *Fractional domain wall statistics in spin chains with anomalous symmetries*
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

variable {d : ℕ}

/-! ### Splitting a chain at four sites -/

/-- Two splits of a chain of `L` sites give the same configuration when their words agree. -/
theorem wallConfig_eq_wallConfig {k l n k' l' n' L : ℕ} (h : k + 1 + l + 1 + n = L)
    (h' : k' + 1 + l' + 1 + n' = L)
    (s : (Fin k → Fin d) × Fin d × (Fin l → Fin d) × Fin d × (Fin n → Fin d))
    (s' : (Fin k' → Fin d) × Fin d × (Fin l' → Fin d) × Fin d × (Fin n' → Fin d))
    (hs : List.ofFn s.1 ++ s.2.1 :: (List.ofFn s.2.2.1 ++ s.2.2.2.1 :: List.ofFn s.2.2.2.2) =
      List.ofFn s'.1 ++ s'.2.1 :: (List.ofFn s'.2.2.1 ++ s'.2.2.2.1 :: List.ofFn s'.2.2.2.2)) :
    wallConfig h s = wallConfig h' s' := by
  apply List.ofFn_injective
  rw [ofFn_wallConfig, ofFn_wallConfig, hs]

/-- The periodic state with two domain walls on a split configuration. -/
theorem twoWallMPV_wallConfig_comp_cast {D D' k l n L : ℕ} (B : MPSTensor d D)
    (e : Fin d → Matrix (Fin D) (Fin D') ℂ) (C : MPSTensor d D')
    (f : Fin d → Matrix (Fin D') (Fin D) ℂ) (h : k + 1 + l + 1 + n = L) (p : Fin k → Fin d)
    (a : Fin d) (μ : Fin l → Fin d) (b : Fin d) (q : Fin n → Fin d) :
    twoWallMPV B e C f (wallConfig h (p, a, μ, b, q) ∘ Fin.cast h) =
      (Kraus.evalWord B (List.ofFn p) * e a * Kraus.evalWord C (List.ofFn μ) * f b *
        Kraus.evalWord B (List.ofFn q)).trace := by
  rw [wallConfig_comp_cast]
  exact twoWallMPV_append B e C f p a μ b q

/-- **Periodic four-wall coefficient between three blocks** (arXiv:2405.00439,
`Papers/2405.00439/MPU-DW.tex` lines 1990--2002):
`tr(B^p e₁^a C^{μ₁} e₂^i E^ν f₂^j C^{μ₃} f₁^b B^q)`. -/
noncomputable def nestedWallCoeff {D D' D'' u u' v w' w : ℕ} (B : MPSTensor d D)
    (e₁ : Fin d → Matrix (Fin D) (Fin D') ℂ) (C : MPSTensor d D')
    (e₂ : Fin d → Matrix (Fin D') (Fin D'') ℂ) (E : MPSTensor d D'')
    (f₂ : Fin d → Matrix (Fin D'') (Fin D') ℂ) (f₁ : Fin d → Matrix (Fin D') (Fin D) ℂ)
    (p : Fin u → Fin d) (a : Fin d) (μ₁ : Fin u' → Fin d) (i : Fin d) (ν : Fin v → Fin d)
    (j : Fin d) (μ₃ : Fin w' → Fin d) (b : Fin d) (q : Fin w → Fin d) : ℂ :=
  (Kraus.evalWord B (List.ofFn p) * e₁ a * Kraus.evalWord C (List.ofFn μ₁) * e₂ i *
    Kraus.evalWord E (List.ofFn ν) * f₂ j * Kraus.evalWord C (List.ofFn μ₃) * f₁ b *
      Kraus.evalWord B (List.ofFn q)).trace

/-- **Periodic four-wall coefficient between two blocks** (arXiv:2405.00439,
`Papers/2405.00439/MPU-DW.tex` lines 1427--1659 (`eq:z2int`), lines 1667--1672 (`signphysop`)):
`tr(B^p e^a C^{μ₁} f^i B^ν e^j C^{μ₃} f^b B^q)`. -/
noncomputable def fourWallCoeff {D D' u u' v w' w : ℕ} (B : MPSTensor d D)
    (e : Fin d → Matrix (Fin D) (Fin D') ℂ) (C : MPSTensor d D')
    (f : Fin d → Matrix (Fin D') (Fin D) ℂ) (p : Fin u → Fin d) (a : Fin d)
    (μ₁ : Fin u' → Fin d) (i : Fin d) (ν : Fin v → Fin d) (j : Fin d) (μ₃ : Fin w' → Fin d)
    (b : Fin d) (q : Fin w → Fin d) : ℂ :=
  nestedWallCoeff B e C f B e f p a μ₁ i ν j μ₃ b q

/-- A configuration split at one pair of sites splits further inside the middle region. -/
theorem exists_wallConfig_wallSplit {u w L : ℕ} (u' v w' : ℕ)
    (h : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L) (τ : Fin L → Fin d) :
    ∃ (p : Fin u → Fin d) (a : Fin d) (μ₁ : Fin u' → Fin d) (i : Fin d) (ν : Fin v → Fin d)
      (j : Fin d) (μ₃ : Fin w' → Fin d) (b : Fin d) (q : Fin w → Fin d),
      τ = wallConfig h (p, a, wallSplit u' v w' (μ₁, i, ν, j, μ₃), b, q) := by
  obtain ⟨⟨p, a, μ, b, q⟩, rfl⟩ := (wallConfig h).surjective τ
  obtain ⟨⟨μ₁, i, ν, j, μ₃⟩, rfl⟩ := (wallSplit u' v w').surjective μ
  exact ⟨p, a, μ₁, i, ν, j, μ₃, b, q, rfl⟩

private theorem wallSplit_apply {k l n : ℕ} (p : Fin k → Fin d) (a : Fin d) (μ : Fin l → Fin d)
    (b : Fin d) (q : Fin n → Fin d) :
    wallSplit k l n (p, a, μ, b, q) =
      Fin.append (Fin.append (Fin.append (Fin.append p ![a]) μ) ![b]) q := rfl

private theorem exists_append_append {k l : ℕ} (τ : Fin (k + 1 + l) → Fin d) :
    ∃ (p : Fin k → Fin d) (a : Fin d) (q : Fin l → Fin d),
      τ = Fin.append (Fin.append p ![a]) q :=
  ⟨_, _, _, eq_append_append τ⟩

private theorem trace_wall_mid {a b b' c c' d' e' f g₁ : ℕ} {X : Matrix (Fin a) (Fin b) ℂ}
    {eL : Matrix (Fin b) (Fin c) ℂ} {c₁ : Matrix (Fin c) (Fin c') ℂ}
    {V : Matrix (Fin c') (Fin d') ℂ} {M : Matrix (Fin d') (Fin e') ℂ}
    {W : Matrix (Fin e') (Fin f) ℂ} {c₂ : Matrix (Fin f) (Fin g₁) ℂ}
    {eR : Matrix (Fin g₁) (Fin b') ℂ} {Y : Matrix (Fin b') (Fin a) ℂ}
    {M' : Matrix (Fin c) (Fin g₁) ℂ} {α : ℂ} (h : c₁ * (V * M * W) * c₂ = α • M') :
    (X * (eL * (c₁ * V)) * M * (W * c₂ * eR) * Y).trace = α * (X * eL * M' * eR * Y).trace := by
  rw [show X * (eL * (c₁ * V)) * M * (W * c₂ * eR) * Y =
      X * eL * (c₁ * (V * M * W) * c₂) * eR * Y by simp only [Matrix.mul_assoc], h]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-! ### Endpoint-agnostic string-operator exchange engine -/

namespace GroupFamily

variable {G X : Type*} [Group G] {F : GroupFamily G (Fin d)} [MulAction G X] {D : X → ℕ}
  {A : (x : X) → MPSTensor d (D x)}

namespace BlockActionData

section StringOperatorExchange

variable (ad : BlockActionData F A) {g : G} {x y z : X} {hxy : g • x = y} {hyz : g • y = z}
  {E : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ}
  {R : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ}
  {e₁ : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ} {f₁ : Fin d → Matrix (Fin (D y)) (Fin (D x)) ℂ}
  {e₂ : Fin d → Matrix (Fin (D y)) (Fin (D z)) ℂ} {f₂ : Fin d → Matrix (Fin (D z)) (Fin (D y)) ℂ}
  (hELx : ∀ a, leftAct E (A x) a = e₁ a * (castIndex D hxy * ad.V g x))
  (hERx : ∀ b, rightAct R (A x) b = ad.W g x * castIndex D hxy.symm * f₁ b)
  (hELy : ∀ a, leftAct E (A y) a = e₂ a * (castIndex D hyz * ad.V g y))
  (hERy : ∀ b, rightAct R (A y) b = ad.W g y * castIndex D hyz.symm * f₂ b)

include hELx hERx in
/-- A string operator whose endpoints map `A x` to `e₁ V_{g,x}` and `W_{g,x} f₁` creates
`twoWallMPV (A x) e₁ (A y) f₁` on `|ψ_{A_x}⟩`. -/
theorem stringOperator_mulVec_mpv {k l n L : ℕ} (h : k + 1 + l + 1 + n = L) :
    stringOperator (F.tensor g) E R k l n h *ᵥ (fun σ ↦ MPTensor.mpv (A x) σ) =
      fun τ ↦ twoWallMPV (A x) e₁ (A y) f₁ (τ ∘ Fin.cast h) := by
  funext τ
  obtain ⟨⟨p, a, μ, b, q⟩, rfl⟩ := (wallConfig h).surjective τ
  rw [stringOperator_mulVec_trace _ _ _ h (fun p ↦ Kraus.evalWord (A x) (List.ofFn p)) (A x)
    (fun μ ↦ Kraus.evalWord (A x) (List.ofFn μ)) (A x)
    (fun q ↦ Kraus.evalWord (A x) (List.ofFn q)) _ (mpv_wallConfig _ h),
    hELx, hERx, physAct_evalWord, twoWallMPV_wallConfig_comp_cast,
    ← (isReduction_castIndex (ad.isReduction g x) hxy).evalWord (List.ofFn μ)]
  simp only [Matrix.mul_assoc]

include hELx hERx in
/-- Endpoint-agnostic nested product, outer string second: acquires `c₁ * c₂` times
`nestedWallCoeff`. -/
theorem stringOperator_outer_mul_inner_mulVec_mpv_apply
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {c₁ c₂ : ℂ}
    (h₁₂ : ad.IsDomainWallAction g hxy hyz e₁ e₂ c₁)
    (h₂₁ : ad.IsDomainWallAction g hyz hxy f₁ f₂ c₂) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
      (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L), N ≤ u' → N ≤ v → N ≤ w' →
      ∀ p a μ₁ i ν j μ₃ b q,
      ((stringOperator (F.tensor g) E R u (u' + 1 + v + 1 + w') w h₂ *
          stringOperator (F.tensor g) E R (u + 1 + u') v (w' + 1 + w) h₁) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ))
          (wallConfig h₂ (p, a, wallSplit u' v w' (μ₁, i, ν, j, μ₃), b, q)) =
        (c₁ * c₂) * nestedWallCoeff (A x) e₁ (A y) e₂ (A z) f₂ f₁ p a μ₁ i ν j μ₃ b q := by
  obtain ⟨N, hN⟩ := BlockActionData.IsDomainWallAction.pair hperm h₁₂ h₂₁
  refine ⟨N, fun u u' v w' w L h₁ h₂ hu' hv hw' p a μ₁ i ν j μ₃ b q ↦ ?_⟩
  rw [← Matrix.mulVec_mulVec, ad.stringOperator_mulVec_mpv hELx hERx h₁,
    stringOperator_mulVec_trace _ _ _ h₂ (fun p ↦ Kraus.evalWord (A x) (List.ofFn p)) (A x)
      (twoWallChain (A x) e₁ (A y) f₁) (A x) (fun q ↦ Kraus.evalWord (A x) (List.ofFn q)) _
      (fun p a μ b q ↦ by
        obtain ⟨⟨μ₁, i, ν, j, μ₃⟩, rfl⟩ := (wallSplit u' v w').surjective μ
        rw [← wallConfig_resplit h₁ h₂, twoWallMPV_wallConfig_comp_cast, wallSplit_apply,
          twoWallChain_append]
        simp only [List.ofFn_fin_append]
        simp [Kraus.evalWord_append, Kraus.evalWord_cons, Matrix.mul_assoc]),
    hELx, hERx, wallSplit_apply, physAct_twoWallChain,
    trace_wall_mid (h := hN (List.ofFn μ₁) (List.ofFn ν) (List.ofFn μ₃) i j
      (by simpa using hu') (by simpa using hv) (by simpa using hw'))]
  simp only [nestedWallCoeff, Matrix.mul_assoc]

include hELx hERx hELy hERy in
/-- Endpoint-agnostic nested product, inner string second: produces `nestedWallCoeff`. -/
theorem stringOperator_inner_mul_outer_mulVec_mpv_apply {u u' v w' w L : ℕ}
    (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
    (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L) p a μ₁ i ν j μ₃ b q :
    ((stringOperator (F.tensor g) E R (u + 1 + u') v (w' + 1 + w) h₁ *
        stringOperator (F.tensor g) E R u (u' + 1 + v + 1 + w') w h₂) *ᵥ
        (fun σ ↦ MPTensor.mpv (A x) σ))
        (wallConfig h₂ (p, a, wallSplit u' v w' (μ₁, i, ν, j, μ₃), b, q)) =
      nestedWallCoeff (A x) e₁ (A y) e₂ (A z) f₂ f₁ p a μ₁ i ν j μ₃ b q := by
  rw [← Matrix.mulVec_mulVec, ad.stringOperator_mulVec_mpv hELx hERx h₂, ← wallConfig_resplit h₁ h₂,
    stringOperator_mulVec_trace _ _ _ h₁ (wallChain (A x) e₁ (A y)) (A y)
      (fun ν ↦ Kraus.evalWord (A y) (List.ofFn ν)) (A y) (wallChain (A y) f₁ (A x)) _
      (fun P' a' ν' b' Q' ↦ by
        rw [eq_append_append P', eq_append_append Q', wallConfig_resplit h₁ h₂,
          twoWallMPV_wallConfig_comp_cast, wallSplit_apply, wallChain_append, wallChain_append]
        simp only [List.ofFn_fin_append]
        simp [Kraus.evalWord_append, Kraus.evalWord_cons, Matrix.mul_assoc]),
    hELy, hERy, physAct_evalWord, wallChain_append, wallChain_append, nestedWallCoeff,
    ← (isReduction_castIndex (ad.isReduction g y) hyz).evalWord (List.ofFn ν)]
  simp only [Matrix.mul_assoc]

include hELx hERx hELy in
/-- Endpoint-agnostic crossed product, second string over the right wall `f₁`: acquires `c₂`
times `nestedWallCoeff`. -/
theorem stringOperator_cross_over_right_mulVec_mpv_apply {c₂ : ℂ}
    (h₂₁ : ad.IsDomainWallAction g hyz hxy f₁ f₂ c₂) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L)
      (h₃ : u + 1 + (u' + 1 + v) + 1 + (w' + 1 + w) = L)
      (h₄ : u + 1 + u' + 1 + (v + 1 + w') + 1 + w = L), N ≤ v → N ≤ w' →
      ∀ p a μ₁ i ν j μ₃ b q,
      ((stringOperator (F.tensor g) E R (u + 1 + u') (v + 1 + w') w h₄ *
          stringOperator (F.tensor g) E R u (u' + 1 + v) (w' + 1 + w) h₃) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ))
          (wallConfig h₂ (p, a, wallSplit u' v w' (μ₁, i, ν, j, μ₃), b, q)) =
        c₂ * nestedWallCoeff (A x) e₁ (A y) e₂ (A z) f₂ f₁ p a μ₁ i ν j μ₃ b q := by
  obtain ⟨N, hN⟩ := h₂₁.physAct_eq
  refine ⟨N, fun u u' v w' w L h₂ h₃ h₄ hv hw' p a μ₁ i ν j μ₃ b q ↦ ?_⟩
  rw [← Matrix.mulVec_mulVec, ad.stringOperator_mulVec_mpv hELx hERx h₃,
    wallConfig_eq_wallConfig h₂ h₄ _ (Fin.append (Fin.append p ![a]) μ₁, i,
      Fin.append (Fin.append ν ![j]) μ₃, b, q)
      (by simp only [wallSplit, Equiv.coe_fn_mk, List.ofFn_fin_append]; simp),
    stringOperator_mulVec_trace _ _ _ h₄ (wallChain (A x) e₁ (A y)) (A y)
      (wallChain (A y) f₁ (A x)) (A x) (fun q ↦ Kraus.evalWord (A x) (List.ofFn q)) _
      (fun P a' M b' q' ↦ by
        obtain ⟨P₁, P₂, P₃, rfl⟩ := exists_append_append P
        obtain ⟨M₁, M₂, M₃, rfl⟩ := exists_append_append M
        rw [wallConfig_eq_wallConfig h₄ h₃ _
            (P₁, P₂, Fin.append (Fin.append P₃ ![a']) M₁, M₂, Fin.append (Fin.append M₃ ![b']) q')
            (by simp only [List.ofFn_fin_append]; simp),
          twoWallMPV_wallConfig_comp_cast, wallChain_append, wallChain_append]
        simp only [List.ofFn_fin_append]
        simp [Kraus.evalWord_append, Kraus.evalWord_cons, Matrix.mul_assoc]),
    hELy, hERx, trace_wall_mid (h := hN v w' hv hw' (Fin.append (Fin.append ν ![j]) μ₃))]
  simp only [nestedWallCoeff, wallChain_append, Matrix.mul_assoc]

end StringOperatorExchange

/-! ### Products of two two-block domain-wall strings -/

variable (ad : BlockActionData F A) {g : G} {x y : X} {hxy : g • x = y} {hyx : g • y = x}
  {Âx : Fin d → Matrix (Fin (D x)) (Fin (D x)) ℂ} {Ây : Fin d → Matrix (Fin (D y)) (Fin (D y)) ℂ}
  {eAB : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ} {eBA : Fin d → Matrix (Fin (D y)) (Fin (D x)) ℂ}

/-- **Nested strings, outer second** (arXiv:2405.00439, `signphysop`, lines 1667--1672; `eq:z2int`,
lines 1427--1659): `O^{[i₂,j₂]} O^{[i₁,j₁]} |ψ_A⟩` is `c_{AB} c_{BA}` times `fourWallCoeff`. -/
theorem wallString_outer_mul_inner_mulVec_mpv_apply
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {cAB cBA : ℂ}
    (hAB : ad.IsDomainWallAction g hxy hyx eAB eBA cAB)
    (hBA : ad.IsDomainWallAction g hyx hxy eBA eAB cBA) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
      (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L), N ≤ u' → N ≤ v → N ≤ w' →
      ∀ p a μ₁ i ν j μ₃ b q,
      ((ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v + 1 + w') w h₂ *
          ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') v (w' + 1 + w) h₁) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ))
          (wallConfig h₂ (p, a, wallSplit u' v w' (μ₁, i, ν, j, μ₃), b, q)) =
        (cAB * cBA) * fourWallCoeff (A x) eAB (A y) eBA p a μ₁ i ν j μ₃ b q :=
  ad.stringOperator_outer_mul_inner_mulVec_mpv_apply
    (ad.leftAct_wallLeftEndpoint_left hÂ) (ad.rightAct_wallRightEndpoint_left hÂ) hperm hAB hBA

/-- **Nested strings, inner second** (arXiv:2405.00439, `signphysop`, lines 1667--1672; `eq:z2int`,
lines 1427--1659): `O^{[i₁,j₁]} O^{[i₂,j₂]} |ψ_A⟩` equals `fourWallCoeff`. -/
theorem wallString_inner_mul_outer_mulVec_mpv_apply
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {u u' v w' w L : ℕ}
    (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
    (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L) p a μ₁ i ν j μ₃ b q :
    ((ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') v (w' + 1 + w) h₁ *
        ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v + 1 + w') w h₂) *ᵥ
        (fun σ ↦ MPTensor.mpv (A x) σ))
          (wallConfig h₂ (p, a, wallSplit u' v w' (μ₁, i, ν, j, μ₃), b, q)) =
      fourWallCoeff (A x) eAB (A y) eBA p a μ₁ i ν j μ₃ b q :=
  ad.stringOperator_inner_mul_outer_mulVec_mpv_apply
    (ad.leftAct_wallLeftEndpoint_left hÂ) (ad.rightAct_wallRightEndpoint_left hÂ)
    (ad.leftAct_wallLeftEndpoint_right hÂ) (ad.rightAct_wallRightEndpoint_right hÂ)
    h₁ h₂ p a μ₁ i ν j μ₃ b q

/-- **Crossed strings, second over `e_{BA}`** (arXiv:2405.00439, `eq:z2int`, lines 1427--1659):
for `j < i < r₂ < r₁`, `O^{[i,r₁]} O^{[j,r₂]} |ψ_A⟩` is `c_{BA}` times `fourWallCoeff`. -/
theorem wallString_cross_over_right_mulVec_mpv_apply
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {cBA : ℂ}
    (hBA : ad.IsDomainWallAction g hyx hxy eBA eAB cBA) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L)
      (h₃ : u + 1 + (u' + 1 + v) + 1 + (w' + 1 + w) = L)
      (h₄ : u + 1 + u' + 1 + (v + 1 + w') + 1 + w = L), N ≤ v → N ≤ w' →
      ∀ p a μ₁ i ν j μ₃ b q,
      ((ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') (v + 1 + w') w h₄ *
          ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v) (w' + 1 + w) h₃) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ))
          (wallConfig h₂ (p, a, wallSplit u' v w' (μ₁, i, ν, j, μ₃), b, q)) =
        cBA * fourWallCoeff (A x) eAB (A y) eBA p a μ₁ i ν j μ₃ b q :=
  ad.stringOperator_cross_over_right_mulVec_mpv_apply
    (ad.leftAct_wallLeftEndpoint_left hÂ) (ad.rightAct_wallRightEndpoint_left hÂ)
    (ad.leftAct_wallLeftEndpoint_right hÂ) hBA

/-- **Crossed strings, second over `e_{AB}`** (arXiv:2405.00439, `eq:z2int`, lines 1427--1659):
for `j < i < r₁ < r₂`, `O^{[j,r₁]} O^{[i,r₂]} |ψ_A⟩` is `c_{AB}` times `fourWallCoeff`. -/
theorem wallString_cross_over_left_mulVec_mpv_apply
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {cAB : ℂ}
    (hAB : ad.IsDomainWallAction g hxy hyx eAB eBA cAB) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L)
      (h₃ : u + 1 + (u' + 1 + v) + 1 + (w' + 1 + w) = L)
      (h₄ : u + 1 + u' + 1 + (v + 1 + w') + 1 + w = L), N ≤ u' → N ≤ v →
      ∀ p a μ₁ i ν j μ₃ b q,
      ((ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v) (w' + 1 + w) h₃ *
          ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') (v + 1 + w') w h₄) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ))
          (wallConfig h₂ (p, a, wallSplit u' v w' (μ₁, i, ν, j, μ₃), b, q)) =
        cAB * fourWallCoeff (A x) eAB (A y) eBA p a μ₁ i ν j μ₃ b q := by
  obtain ⟨N, hN⟩ := hAB.physAct_eq
  refine ⟨N, fun u u' v w' w L h₂ h₃ h₄ hu' hv p a μ₁ i ν j μ₃ b q ↦ ?_⟩
  rw [← Matrix.mulVec_mulVec, wallString_mulVec_mpv_left ad hÂ h₄,
    wallConfig_eq_wallConfig h₂ h₃ _ (p, a, Fin.append (Fin.append μ₁ ![i]) ν, j,
      Fin.append (Fin.append μ₃ ![b]) q)
      (by simp only [wallSplit, Equiv.coe_fn_mk, List.ofFn_fin_append]; simp),
    wallString, stringOperator_mulVec_trace _ _ _ h₃ (fun p ↦ Kraus.evalWord (A x) (List.ofFn p))
      (A x) (wallChain (A x) eAB (A y)) (A y) (wallChain (A y) eBA (A x)) _
      (fun p' a' M b' Q ↦ by
        obtain ⟨M₁, M₂, M₃, rfl⟩ := exists_append_append M
        obtain ⟨Q₁, Q₂, Q₃, rfl⟩ := exists_append_append Q
        rw [wallConfig_eq_wallConfig h₃ h₄ _
            (Fin.append (Fin.append p' ![a']) M₁, M₂, Fin.append (Fin.append M₃ ![b']) Q₁, Q₂, Q₃)
            (by simp only [List.ofFn_fin_append]; simp),
          twoWallMPV_wallConfig_comp_cast, wallChain_append, wallChain_append]
        simp only [List.ofFn_fin_append]
        simp [Kraus.evalWord_append, Kraus.evalWord_cons, Matrix.mul_assoc]),
    leftAct_wallLeftEndpoint_left ad hÂ, rightAct_wallRightEndpoint_right ad hÂ,
    trace_wall_mid (h := hN u' v hu' hv (Fin.append (Fin.append μ₁ ![i]) ν))]
  simp only [fourWallCoeff, nestedWallCoeff, wallChain_append, Matrix.mul_assoc]

/-- **Exchange of two domain-wall strings** (arXiv:2405.00439, `signphysop`,
`Papers/2405.00439/MPU-DW.tex` lines 1667--1672): for `i₂ < i₁ < j₁ < j₂` with long inner regions,
`O^{[i₂,j₂]} O^{[i₁,j₁]} |ψ_A⟩ = c_{AB} c_{BA} O^{[i₁,j₁]} O^{[i₂,j₂]} |ψ_A⟩`. -/
theorem wallString_mul_wallString_mulVec_mpv
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {cAB cBA : ℂ}
    (hAB : ad.IsDomainWallAction g hxy hyx eAB eBA cAB)
    (hBA : ad.IsDomainWallAction g hyx hxy eBA eAB cBA) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
      (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L), N ≤ u' → N ≤ v → N ≤ w' →
      (ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v + 1 + w') w h₂ *
          ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') v (w' + 1 + w) h₁) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ) =
        (cAB * cBA) • ((ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') v (w' + 1 + w) h₁ *
          ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v + 1 + w') w h₂) *ᵥ
            (fun σ ↦ MPTensor.mpv (A x) σ)) := by
  obtain ⟨N, hN⟩ := ad.wallString_outer_mul_inner_mulVec_mpv_apply hperm hÂ hAB hBA
  refine ⟨N, fun u u' v w' w L h₁ h₂ hu' hv hw' ↦ funext fun τ ↦ ?_⟩
  obtain ⟨p, a, μ₁, i, ν, j, μ₃, b, q, rfl⟩ := exists_wallConfig_wallSplit u' v w' h₂ τ
  rw [Pi.smul_apply, smul_eq_mul, hN u u' v w' w L h₁ h₂ hu' hv hw',
    ad.wallString_inner_mul_outer_mulVec_mpv_apply hÂ h₁ h₂]

/-- **Exchange of two domain-wall strings, printed orientation** (arXiv:2405.00439, `signphysop`,
lines 1667--1672; `U² = 1`, lines 835--839):
`O^{[i₁,j₁]} O^{[i₂,j₂]} |ψ_A⟩ = c_{AB} c_{BA} O^{[i₂,j₂]} O^{[i₁,j₁]} |ψ_A⟩`. -/
theorem wallString_mul_wallString_mulVec_mpv_of_mpo_mul_self_eq_one
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hU : ∀ L, 0 < L → mpo (F.tensor g) L * mpo (F.tensor g) L = 1)
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {cAB cBA : ℂ}
    (hAB : ad.IsDomainWallAction g hxy hyx eAB eBA cAB)
    (hBA : ad.IsDomainWallAction g hyx hxy eBA eAB cBA) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
      (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L), N ≤ u' → N ≤ v → N ≤ w' →
      (ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') v (w' + 1 + w) h₁ *
          ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v + 1 + w') w h₂) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ) =
        (cAB * cBA) • ((ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v + 1 + w') w h₂ *
          ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') v (w' + 1 + w) h₁) *ᵥ
            (fun σ ↦ MPTensor.mpv (A x) σ)) := by
  have hc := hAB.mul_sq_eq_one_of_mpo_mul_self_eq_one
    (isInjective_of_physPairing_eq_one hÂ.left_left).isNormal
    (isInjective_of_physPairing_eq_one hÂ.right_right).isNormal hperm hU hBA
  obtain ⟨N, hN⟩ := ad.wallString_mul_wallString_mulVec_mpv hperm hÂ hAB hBA
  refine ⟨N, fun u u' v w' w L h₁ h₂ hu' hv hw' ↦ ?_⟩
  rw [hN u u' v w' w L h₁ h₂ hu' hv hw', smul_smul, ← sq, hc, one_smul]

/-! ### Exchange of two left endpoints -/

/-- **Exchange of two left endpoints, far right endpoint** (arXiv:2405.00439, `eq:z2int`,
lines 1427--1659): for `j < i < r₂ < r₁`,
`O^{[j,r₁]} O^{[i,r₂]} |ψ_A⟩ = c_{AB} O^{[i,r₁]} O^{[j,r₂]} |ψ_A⟩`. -/
theorem wallString_mul_wallString_mulVec_mpv_swap_left_far
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {cAB cBA : ℂ}
    (hAB : ad.IsDomainWallAction g hxy hyx eAB eBA cAB)
    (hBA : ad.IsDomainWallAction g hyx hxy eBA eAB cBA) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
      (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L)
      (h₃ : u + 1 + (u' + 1 + v) + 1 + (w' + 1 + w) = L)
      (h₄ : u + 1 + u' + 1 + (v + 1 + w') + 1 + w = L), N ≤ u' → N ≤ v → N ≤ w' →
      (ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v + 1 + w') w h₂ *
          ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') v (w' + 1 + w) h₁) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ) =
        cAB • ((ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') (v + 1 + w') w h₄ *
          ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v) (w' + 1 + w) h₃) *ᵥ
            (fun σ ↦ MPTensor.mpv (A x) σ)) := by
  obtain ⟨N₁, hN₁⟩ := ad.wallString_outer_mul_inner_mulVec_mpv_apply hperm hÂ hAB hBA
  obtain ⟨N₂, hN₂⟩ := ad.wallString_cross_over_right_mulVec_mpv_apply hÂ hBA
  refine ⟨N₁ + N₂, fun u u' v w' w L h₁ h₂ h₃ h₄ hu' hv hw' ↦ funext fun τ ↦ ?_⟩
  obtain ⟨p, a, μ₁, i, ν, j, μ₃, b, q, rfl⟩ := exists_wallConfig_wallSplit u' v w' h₂ τ
  rw [Pi.smul_apply, smul_eq_mul, hN₁ u u' v w' w L h₁ h₂ (by omega) (by omega) (by omega),
    hN₂ u u' v w' w L h₂ h₃ h₄ (by omega) (by omega), mul_assoc]

/-- **Exchange of two left endpoints, near right endpoint** (arXiv:2405.00439, `eq:z2int`,
lines 1427--1659): for `j < i < r₁ < r₂`,
`O^{[j,r₁]} O^{[i,r₂]} |ψ_A⟩ = c_{AB} O^{[i,r₁]} O^{[j,r₂]} |ψ_A⟩`. -/
theorem wallString_mul_wallString_mulVec_mpv_swap_left_near
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {cAB : ℂ}
    (hAB : ad.IsDomainWallAction g hxy hyx eAB eBA cAB) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
      (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L)
      (h₃ : u + 1 + (u' + 1 + v) + 1 + (w' + 1 + w) = L)
      (h₄ : u + 1 + u' + 1 + (v + 1 + w') + 1 + w = L), N ≤ u' → N ≤ v →
      (ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v) (w' + 1 + w) h₃ *
          ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') (v + 1 + w') w h₄) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ) =
        cAB • ((ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') v (w' + 1 + w) h₁ *
          ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v + 1 + w') w h₂) *ᵥ
            (fun σ ↦ MPTensor.mpv (A x) σ)) := by
  obtain ⟨N, hN⟩ := ad.wallString_cross_over_left_mulVec_mpv_apply hÂ hAB
  refine ⟨N, fun u u' v w' w L h₁ h₂ h₃ h₄ hu' hv ↦ funext fun τ ↦ ?_⟩
  obtain ⟨p, a, μ₁, i, ν, j, μ₃, b, q, rfl⟩ := exists_wallConfig_wallSplit u' v w' h₂ τ
  rw [Pi.smul_apply, smul_eq_mul, hN u u' v w' w L h₂ h₃ h₄ hu' hv,
    ad.wallString_inner_mul_outer_mulVec_mpv_apply hÂ h₁ h₂]

end BlockActionData

end GroupFamily

section DomainWallDetector

/-! ### Detecting the anomaly with truncations that act as domain-wall strings -/

namespace GroupFamily

variable {G : Type} {X : Type*} [Group G] {F : GroupFamily G (Fin d)} [MulAction G X] {D : X → ℕ}
  {A : (x : X) → MPSTensor d (D x)}

namespace BlockActionData

variable (ad : BlockActionData F A) {g : G} {x y : X} {hxy : g • x = y} {hyx : g • y = x}
  {Âx : Fin d → Matrix (Fin (D x)) (Fin (D x)) ℂ} {Ây : Fin d → Matrix (Fin (D y)) (Fin (D y)) ℂ}
  {eAB : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ} {eBA : Fin d → Matrix (Fin (D y)) (Fin (D x)) ℂ}

/-- **The detector of truncations acting as domain-wall strings** (arXiv:2405.00439, `detecZ2`,
`Papers/2405.00439/MPU-DW.tex` lines 2077--2102, under the scope restriction of the module
docstring). Let `O₁ = O^{[i₁,j₁]}` and `O₂ = O^{[i₂,j₂]}` be domain-wall strings on sites
`i₂ < i₁ < j₁ < j₂`, here at `u + 1 + u'`, `u + 1 + u' + 1 + v` and `u`,
`u + 1 + u' + 1 + v + 1 + w'`, whose three inner regions are longer than a fixed buffer. If
`U₁` and `U₂` are unitary with `U₂ U₁ |ψ_A⟩ = O₂ O₁ |ψ_A⟩` and
`U₁ U₂ |ψ_A⟩ = O₁ O₂ |ψ_A⟩`, then

`⟨ψ_A| U₂† U₁† U₂ U₁ |ψ_A⟩ = c_{AB} c_{BA} ⟨ψ_A|ψ_A⟩`.

The strings satisfy `O₂ O₁ |ψ_A⟩ = c_{AB} c_{BA} O₁ O₂ |ψ_A⟩`
(`wallString_mul_wallString_mulVec_mpv`), so `U₂ U₁ |ψ_A⟩ = c_{AB} c_{BA} U₁ U₂ |ψ_A⟩`, and the
commutator of two unitaries then acts on `|ψ_A⟩` by this phase
(`Matrix.star_dotProduct_groupCommutator_mulVec`). -/
theorem star_dotProduct_groupCommutator_mulVec_mpv_of_wallString
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {cAB cBA : ℂ}
    (hAB : ad.IsDomainWallAction g hxy hyx eAB eBA cAB)
    (hBA : ad.IsDomainWallAction g hyx hxy eBA eAB cBA) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
      (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L), N ≤ u' → N ≤ v → N ≤ w' →
      ∀ U₁ U₂ : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ, U₁ᴴ * U₁ = 1 → U₂ᴴ * U₂ = 1 →
      (U₂ * U₁) *ᵥ (fun σ ↦ MPTensor.mpv (A x) σ) =
          (ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v + 1 + w') w h₂ *
            ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') v (w' + 1 + w) h₁) *ᵥ
            (fun σ ↦ MPTensor.mpv (A x) σ) →
      (U₁ * U₂) *ᵥ (fun σ ↦ MPTensor.mpv (A x) σ) =
          (ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') v (w' + 1 + w) h₁ *
            ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v + 1 + w') w h₂) *ᵥ
            (fun σ ↦ MPTensor.mpv (A x) σ) →
      star (fun σ ↦ MPTensor.mpv (A x) σ) ⬝ᵥ
          (Matrix.groupCommutator U₁ U₂ *ᵥ (fun σ ↦ MPTensor.mpv (A x) σ)) =
        (cAB * cBA) *
          (star (fun σ : Fin L → Fin d ↦ MPTensor.mpv (A x) σ) ⬝ᵥ
            (fun σ : Fin L → Fin d ↦ MPTensor.mpv (A x) σ)) := by
  obtain ⟨N, hN⟩ := ad.wallString_mul_wallString_mulVec_mpv hperm hÂ hAB hBA
  refine ⟨N, fun u u' v w' w L h₁ h₂ hu' hv hw' U₁ U₂ hU₁ hU₂ h₂₁ h₁₂ ↦ ?_⟩
  refine Matrix.star_dotProduct_groupCommutator_mulVec hU₁ hU₂ ?_
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h₂₁, h₁₂, hN u u' v w' w L h₁ h₂ hu' hv hw']

/-- **The detector of truncations acting as domain-wall strings measures the anomaly**
(arXiv:2405.00439, `detecZ2`, `Papers/2405.00439/MPU-DW.tex` lines 2077--2102, with `eq:CC-LL`,
lines 1020--1121, under the scope restriction of the module docstring): for an involution `g`
of a normal representation exchanging the blocks `x` and `y`, and unitaries `U₁`, `U₂` whose two
products on `|ψ_A⟩` agree with those of the nested domain-wall strings,

`⟨ψ_A| U₂† U₁† U₂ U₁ |ψ_A⟩ = ω(g,g,g) ω(g,1,g) ⟨ψ_A|ψ_A⟩`.

For fusion tensors trivial on the identity, as in the source, `ω(g,1,g) = 1`. -/
theorem star_dotProduct_groupCommutator_mulVec_mpv_eq_omega {fd : FusionData F}
    (hF : F.IsNormalRepresentation) (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) (hg : g * g = 1)
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {cAB cBA : ℂ}
    (hAB : ad.IsDomainWallAction g hxy hyx eAB eBA cAB)
    (hBA : ad.IsDomainWallAction g hyx hxy eBA eAB cBA) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
      (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L), N ≤ u' → N ≤ v → N ≤ w' →
      ∀ U₁ U₂ : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ, U₁ᴴ * U₁ = 1 → U₂ᴴ * U₂ = 1 →
      (U₂ * U₁) *ᵥ (fun σ ↦ MPTensor.mpv (A x) σ) =
          (ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v + 1 + w') w h₂ *
            ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') v (w' + 1 + w) h₁) *ᵥ
            (fun σ ↦ MPTensor.mpv (A x) σ) →
      (U₁ * U₂) *ᵥ (fun σ ↦ MPTensor.mpv (A x) σ) =
          (ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + u') v (w' + 1 + w) h₁ *
            ad.wallString g hxy hyx Âx Ây eAB eBA u (u' + 1 + v + 1 + w') w h₂) *ᵥ
            (fun σ ↦ MPTensor.mpv (A x) σ) →
      star (fun σ ↦ MPTensor.mpv (A x) σ) ⬝ᵥ
          (Matrix.groupCommutator U₁ U₂ *ᵥ (fun σ ↦ MPTensor.mpv (A x) σ)) =
        ((fd.omega (g, g, g) * fd.omega (g, 1, g) : ℂˣ) : ℂ) *
          (star (fun σ : Fin L → Fin d ↦ MPTensor.mpv (A x) σ) ⬝ᵥ
            (fun σ : Fin L → Fin d ↦ MPTensor.mpv (A x) σ)) := by
  rw [← IsDomainWallAction.mul_eq_omega_of_mul_self_eq_one (fd := fd) hF hA hD hperm hg hAB hBA]
  exact ad.star_dotProduct_groupCommutator_mulVec_mpv_of_wallString hperm hÂ hAB hBA

end BlockActionData

end GroupFamily

end DomainWallDetector

end MPOTensor
