/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorGroup.DomainWallFamily
public import TNLean.MPS.FundamentalTheorem.OperatorGroup.DomainWallStringExchange

/-!
# Domain-wall strings of a finite group and the exchange of two `g`-domain walls

Garre-Rubio and Schuch (arXiv:2405.00439, Section IV.B, `Papers/2405.00439/MPU-DW.tex`
lines 1934--2005) create a pair of domain walls from `x` to `g x` on `|ψ_{A_x}⟩` by a string of
`U_g` closed by `∑_x V_{g,x} e_{x,gx} Â_x` and `∑_x W_{g,x} e_{gx,x} Â_x` (`eq:DWophysG`,
`eq:defEndTG`). For separated left inverses (`IsSeparatingLeftInverseFamily`) and a domain-wall
family with phases `B^g_{y,z}` (`IsDomainWallFamily`, `eq:localcdefG`), this module defines
`groupWallString` and delegates its creation and exchange identities to the endpoint-agnostic
engine of `DomainWallStringExchange`.

**Local fix (nondegenerate domain walls, blocked local action):** the walls of the family and its
phases are nonzero, and `eq:localcdefG` holds against regions longer than a buffer through
`IsDomainWallAction`; the endpoints act on one site, as at the renormalization fixed point of the
source (lines 1358 and 1422--1425). Documented in
`docs/paper-gaps/gs24_domain_wall_nondegenerate.tex`.

**Scope restriction (glued half-chain operators):** the exchange of two left endpoints is proved
for half-chain operators glued with right endpoints of `g`-strings, not as an identity of
half-chain tensors with open legs; documented in
`docs/paper-gaps/gs24_domain_wall_half_string_gluing.tex`.

## References
- [arXiv:2405.00439](https://arxiv.org/abs/2405.00439) -- Garre-Rubio, Schuch,
  *Fractional domain wall statistics in spin chains with anomalous symmetries*
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

variable {d D₁ m n : ℕ}

/-! ### Sums of endpoint tensors -/

/-- The left action of the zero endpoint tensor on any tensor is zero. -/
theorem leftAct_zero (C : Fin d → Matrix (Fin m) (Fin n) ℂ) (a : Fin d) :
    leftAct (0 : Fin d → Fin d → Matrix (Fin 1) (Fin D₁) ℂ) C a = 0 := by
  ext
  simp [leftAct]

/-- The right action of the zero endpoint tensor on any tensor is zero. -/
theorem rightAct_zero (C : Fin d → Matrix (Fin m) (Fin n) ℂ) (b : Fin d) :
    rightAct (0 : Fin d → Fin d → Matrix (Fin D₁) (Fin 1) ℂ) C b = 0 := by
  ext
  simp [rightAct]

/-- The action of a left endpoint is additive over finite sums of endpoints. -/
theorem leftAct_sum {ι : Type*} (s : Finset ι) (E : ι → Fin d → Fin d → Matrix (Fin 1) (Fin D₁) ℂ)
    (C : Fin d → Matrix (Fin m) (Fin n) ℂ) (a : Fin d) :
    leftAct (∑ z ∈ s, E z) C a = ∑ z ∈ s, leftAct (E z) C a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leftAct_zero]
  | insert z s hz ih => rw [Finset.sum_insert hz, Finset.sum_insert hz, leftAct_add, ih]

/-- The action of a right endpoint is additive over finite sums of endpoints. -/
theorem rightAct_sum {ι : Type*} (s : Finset ι)
    (E : ι → Fin d → Fin d → Matrix (Fin D₁) (Fin 1) ℂ) (C : Fin d → Matrix (Fin m) (Fin n) ℂ)
    (b : Fin d) :
    rightAct (∑ z ∈ s, E z) C b = ∑ z ∈ s, rightAct (E z) C b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rightAct_zero]
  | insert z s hz ih => rw [Finset.sum_insert hz, Finset.sum_insert hz, rightAct_add, ih]

namespace GroupFamily

variable {G X : Type*} [Group G] {F : GroupFamily G (Fin d)} [MulAction G X] {D : X → ℕ}
  {A : (x : X) → MPSTensor d (D x)}

/-- **Left inverses of all blocks with separated supports** (arXiv:2405.00439, lines 1422--1425,
`eq:defEndTG`, lines 1963--1979): `Â_x` is a left inverse of `A_x` and annihilates `A_y` for
`y ≠ x`. -/
structure IsSeparatingLeftInverseFamily (Â : (x : X) → Fin d → Matrix (Fin (D x)) (Fin (D x)) ℂ)
    (A : (x : X) → MPSTensor d (D x)) : Prop where
  /-- `Â_x` is a left inverse of `A_x`. -/
  self : ∀ x, physPairing (Â x) (A x) = 1
  /-- `Â_x` annihilates `A_y` for `y ≠ x`. -/
  ne : ∀ x y, x ≠ y → physPairing (Â x) (A y) = 0

namespace BlockActionData

variable [Fintype X] (ad : BlockActionData F A) (g : G)
  (Â : (x : X) → Fin d → Matrix (Fin (D x)) (Fin (D x)) ℂ)
  (e : (y z : X) → Fin d → Matrix (Fin (D y)) (Fin (D z)) ℂ)

/-- **Left endpoint tensor of a `g`-string** (arXiv:2405.00439, `eq:defEndTG`, lines 1963--1979):
`∑_x V_{g,x} e_{x,gx} Â_x`. -/
noncomputable def groupWallLeftEndpoint : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ :=
  ∑ z, leftEndpoint (Â z) (e z (g • z)) (ad.V g z)

/-- **Right endpoint tensor of a `g`-string** (arXiv:2405.00439, line 1421):
`∑_x W_{g,x} e_{gx,x} Â_x`. -/
noncomputable def groupWallRightEndpoint : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ :=
  ∑ z, rightEndpoint (Â z) (ad.W g z) (e (g • z) z)

/-- **The `g`-string** `O_g^{[i,j]}` (arXiv:2405.00439, `eq:DWophysG`, lines 1938--1962) on
`L = k + 1 + l + 1 + n` sites with endpoints at `k` and `k + 1 + l`. -/
noncomputable def groupWallString {L : ℕ} (k l n : ℕ) (h : k + 1 + l + 1 + n = L) :
    Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ :=
  stringOperator (F.tensor g) (ad.groupWallLeftEndpoint g Â e) (ad.groupWallRightEndpoint g Â e)
    k l n h

variable {g Â e}

/-- On `A_x` the left endpoint leaves `e_{x,gx} V_{g,x}`. -/
theorem leftAct_groupWallLeftEndpoint (hÂ : IsSeparatingLeftInverseFamily Â A) (x : X)
    (a : Fin d) :
    leftAct (ad.groupWallLeftEndpoint g Â e) (A x) a = e x (g • x) a * ad.V g x := by
  classical
  rw [groupWallLeftEndpoint, leftAct_sum, Fintype.sum_eq_single x fun z hz ↦
    leftAct_leftEndpoint_eq_zero _ _ _ (hÂ.ne z x hz) a, leftAct_leftEndpoint _ _ _ (hÂ.self x)]

/-- On `A_x` the right endpoint leaves `W_{g,x} e_{gx,x}`. -/
theorem rightAct_groupWallRightEndpoint (hÂ : IsSeparatingLeftInverseFamily Â A) (x : X)
    (b : Fin d) :
    rightAct (ad.groupWallRightEndpoint g Â e) (A x) b = ad.W g x * e (g • x) x b := by
  classical
  rw [groupWallRightEndpoint, rightAct_sum, Fintype.sum_eq_single x fun z hz ↦
    rightAct_rightEndpoint_eq_zero _ _ _ (hÂ.ne z x hz) b,
    rightAct_rightEndpoint _ _ _ (hÂ.self x)]

private theorem leftAct_groupWall (hÂ : IsSeparatingLeftInverseFamily Â A) (x : X) (a : Fin d) :
    leftAct (ad.groupWallLeftEndpoint g Â e) (A x) a =
      e x (g • x) a * (castIndex D (rfl : g • x = g • x) * ad.V g x) := by
  simpa using ad.leftAct_groupWallLeftEndpoint hÂ x a

private theorem rightAct_groupWall (hÂ : IsSeparatingLeftInverseFamily Â A) (x : X) (b : Fin d) :
    rightAct (ad.groupWallRightEndpoint g Â e) (A x) b =
      ad.W g x * castIndex D (rfl : g • x = g • x).symm * e (g • x) x b := by
  simpa using ad.rightAct_groupWallRightEndpoint hÂ x b

/-- **The `g`-string creates two domain walls** (arXiv:2405.00439, `eq:DWophysG`,
lines 1938--1962): `O_g^{[i,j]} |ψ_{A_x}⟩ = |ψ(x,gx)⟩` on every chain of length `L ≥ 2`. -/
theorem groupWallString_mulVec_mpv (hÂ : IsSeparatingLeftInverseFamily Â A) {k l n L : ℕ}
    (h : k + 1 + l + 1 + n = L) (x : X) :
    ad.groupWallString g Â e k l n h *ᵥ (fun σ ↦ MPTensor.mpv (A x) σ) =
      fun τ ↦ twoWallMPV (A x) (e x (g • x)) (A (g • x)) (e (g • x) x) (τ ∘ Fin.cast h) :=
  ad.stringOperator_mulVec_mpv (ad.leftAct_groupWall hÂ x) (ad.rightAct_groupWall hÂ x) h

variable {B : G → X → X → ℂ}

/-- **Nested `g`-strings, outer second** (arXiv:2405.00439, `eq:localcdefG`, `eq:DWophysG`,
lines 1896--1962): acquires `B^g_{x,gx} B^g_{gx,x}` times `nestedWallCoeff`. -/
theorem groupWallString_outer_mul_inner_mulVec_mpv_apply
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hÂ : IsSeparatingLeftInverseFamily Â A) (hB : ad.IsDomainWallFamily e B) (x : X) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
      (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L), N ≤ u' → N ≤ v → N ≤ w' →
      ∀ p a μ₁ i ν j μ₃ b q,
      ((ad.groupWallString g Â e u (u' + 1 + v + 1 + w') w h₂ *
          ad.groupWallString g Â e (u + 1 + u') v (w' + 1 + w) h₁) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ))
          (wallConfig h₂ (p, a, wallSplit u' v w' (μ₁, i, ν, j, μ₃), b, q)) =
        (B g x (g • x) * B g (g • x) x) *
          nestedWallCoeff (A x) (e x (g • x)) (A (g • x)) (e (g • x) (g • g • x)) (A (g • g • x))
            (e (g • g • x) (g • x)) (e (g • x) x) p a μ₁ i ν j μ₃ b q :=
  ad.stringOperator_outer_mul_inner_mulVec_mpv_apply
    (ad.leftAct_groupWall hÂ x) (ad.rightAct_groupWall hÂ x) hperm
    (hB g x (g • x)) (hB g (g • x) x)

/-- **Nested `g`-strings, inner second** (arXiv:2405.00439, `eq:DWophysG`, lines 1938--1962):
acts inside `A_{gx}` and produces `nestedWallCoeff`. -/
theorem groupWallString_inner_mul_outer_mulVec_mpv_apply
    (hÂ : IsSeparatingLeftInverseFamily Â A) (x : X) {u u' v w' w L : ℕ}
    (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
    (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L) p a μ₁ i ν j μ₃ b q :
    ((ad.groupWallString g Â e (u + 1 + u') v (w' + 1 + w) h₁ *
        ad.groupWallString g Â e u (u' + 1 + v + 1 + w') w h₂) *ᵥ
        (fun σ ↦ MPTensor.mpv (A x) σ))
          (wallConfig h₂ (p, a, wallSplit u' v w' (μ₁, i, ν, j, μ₃), b, q)) =
      nestedWallCoeff (A x) (e x (g • x)) (A (g • x)) (e (g • x) (g • g • x)) (A (g • g • x))
        (e (g • g • x) (g • x)) (e (g • x) x) p a μ₁ i ν j μ₃ b q :=
  ad.stringOperator_inner_mul_outer_mulVec_mpv_apply
    (ad.leftAct_groupWall hÂ x) (ad.rightAct_groupWall hÂ x)
    (ad.leftAct_groupWall hÂ (g • x)) (ad.rightAct_groupWall hÂ (g • x))
    h₁ h₂ p a μ₁ i ν j μ₃ b q

/-- **Exchange of nested `g`-strings** (arXiv:2405.00439, lines 1896--1962; finite-group
`signphysop`): `O_g^{[i₂,j₂]} O_g^{[i₁,j₁]} |ψ_{A_x}⟩ =
B^g_{x,gx} B^g_{gx,x} O_g^{[i₁,j₁]} O_g^{[i₂,j₂]} |ψ_{A_x}⟩`. -/
theorem groupWallString_mul_groupWallString_mulVec_mpv
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hÂ : IsSeparatingLeftInverseFamily Â A) (hB : ad.IsDomainWallFamily e B) (x : X) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
      (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L), N ≤ u' → N ≤ v → N ≤ w' →
      (ad.groupWallString g Â e u (u' + 1 + v + 1 + w') w h₂ *
          ad.groupWallString g Â e (u + 1 + u') v (w' + 1 + w) h₁) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ) =
        (B g x (g • x) * B g (g • x) x) •
          ((ad.groupWallString g Â e (u + 1 + u') v (w' + 1 + w) h₁ *
            ad.groupWallString g Â e u (u' + 1 + v + 1 + w') w h₂) *ᵥ
              (fun σ ↦ MPTensor.mpv (A x) σ)) := by
  obtain ⟨N, hN⟩ := ad.groupWallString_outer_mul_inner_mulVec_mpv_apply hperm hÂ hB x
  refine ⟨N, fun u u' v w' w L h₁ h₂ hu' hv hw' ↦ funext fun τ ↦ ?_⟩
  obtain ⟨p, a, μ₁, i, ν, j, μ₃, b, q, rfl⟩ := exists_wallConfig_wallSplit u' v w' h₂ τ
  rw [Pi.smul_apply, smul_eq_mul, hN u u' v w' w L h₁ h₂ hu' hv hw',
    groupWallString_inner_mul_outer_mulVec_mpv_apply ad hÂ x h₁ h₂]

/-- **Crossed `g`-strings** (arXiv:2405.00439, `eq:localcdefG`, `eq:DWophysG`, lines 1896--1962):
for `j < i < r₂ < r₁`, the second string passes over `e_{gx,x}` and acquires `B^g_{gx,x}`. -/
theorem groupWallString_cross_mulVec_mpv_apply (hÂ : IsSeparatingLeftInverseFamily Â A)
    (hB : ad.IsDomainWallFamily e B) (x : X) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L)
      (h₃ : u + 1 + (u' + 1 + v) + 1 + (w' + 1 + w) = L)
      (h₄ : u + 1 + u' + 1 + (v + 1 + w') + 1 + w = L), N ≤ v → N ≤ w' →
      ∀ p a μ₁ i ν j μ₃ b q,
      ((ad.groupWallString g Â e (u + 1 + u') (v + 1 + w') w h₄ *
          ad.groupWallString g Â e u (u' + 1 + v) (w' + 1 + w) h₃) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ))
          (wallConfig h₂ (p, a, wallSplit u' v w' (μ₁, i, ν, j, μ₃), b, q)) =
        B g (g • x) x *
          nestedWallCoeff (A x) (e x (g • x)) (A (g • x)) (e (g • x) (g • g • x)) (A (g • g • x))
            (e (g • g • x) (g • x)) (e (g • x) x) p a μ₁ i ν j μ₃ b q :=
  ad.stringOperator_cross_over_right_mulVec_mpv_apply
    (ad.leftAct_groupWall hÂ x) (ad.rightAct_groupWall hÂ x)
    (ad.leftAct_groupWall hÂ (g • x)) (hB g (g • x) x)

/-- **Exchange of two `g`-domain walls** (arXiv:2405.00439, lines 1990--2002): for
`j < i < r₂ < r₁`, `O_g^{[j,r₁]} O_g^{[i,r₂]} |ψ_{A_x}⟩ =
B^g_{x,gx} O_g^{[i,r₁]} O_g^{[j,r₂]} |ψ_{A_x}⟩`. -/
theorem groupWallString_mul_groupWallString_mulVec_mpv_swap_left
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hÂ : IsSeparatingLeftInverseFamily Â A) (hB : ad.IsDomainWallFamily e B) (x : X) :
    ∃ N : ℕ, ∀ (u u' v w' w L : ℕ) (h₁ : u + 1 + u' + 1 + v + 1 + (w' + 1 + w) = L)
      (h₂ : u + 1 + (u' + 1 + v + 1 + w') + 1 + w = L)
      (h₃ : u + 1 + (u' + 1 + v) + 1 + (w' + 1 + w) = L)
      (h₄ : u + 1 + u' + 1 + (v + 1 + w') + 1 + w = L), N ≤ u' → N ≤ v → N ≤ w' →
      (ad.groupWallString g Â e u (u' + 1 + v + 1 + w') w h₂ *
          ad.groupWallString g Â e (u + 1 + u') v (w' + 1 + w) h₁) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ) =
        B g x (g • x) • ((ad.groupWallString g Â e (u + 1 + u') (v + 1 + w') w h₄ *
          ad.groupWallString g Â e u (u' + 1 + v) (w' + 1 + w) h₃) *ᵥ
            (fun σ ↦ MPTensor.mpv (A x) σ)) := by
  obtain ⟨N₁, hN₁⟩ := ad.groupWallString_outer_mul_inner_mulVec_mpv_apply hperm hÂ hB x
  obtain ⟨N₂, hN₂⟩ := ad.groupWallString_cross_mulVec_mpv_apply hÂ hB x
  refine ⟨N₁ + N₂, fun u u' v w' w L h₁ h₂ h₃ h₄ hu' hv hw' ↦ funext fun τ ↦ ?_⟩
  obtain ⟨p, a, μ₁, i, ν, j, μ₃, b, q, rfl⟩ := exists_wallConfig_wallSplit u' v w' h₂ τ
  rw [Pi.smul_apply, smul_eq_mul, hN₁ u u' v w' w L h₁ h₂ (by omega) (by omega) (by omega),
    hN₂ u u' v w' w L h₂ h₃ h₄ (by omega) (by omega), mul_assoc]

end BlockActionData

end GroupFamily

end MPOTensor
