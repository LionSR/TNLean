/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorGroup.DomainWallHalfChain
import TNLean.MPS.FundamentalTheorem.OperatorGroup.DomainWallExchange
import TNLean.MPS.Tensor.Reduction.ReductionResidual
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# Triple-exchange statistics of open-leg half-chain domain-wall operators

Garre-Rubio and Schuch (arXiv:2405.00439, Section III.F, `DWstat`, `Papers/2405.00439/MPU-DW.tex`
lines 1659--1665, and Section IV.C, lines 2013--2016) determine the exchange statistics of domain
wall excitations by performing two successive exchanges on three open-leg half-chain operators
`O^{[k]}_z O^{[j]}_y O^{[i]}_x |ψ_A⟩` at sites `k < j < i`:

`O^{[k]}_z O^{[j]}_y O^{[i]}_x |ψ_A⟩_{α,β}`
`= c_{AB} O^{[k]}_z O^{[i]}_y O^{[j]}_x |ψ_A⟩_{α,β}`
`= (c_{AB} c_{BA}) O^{[i]}_z O^{[k]}_y O^{[j]}_x |ψ_A⟩_{α,β}`.

The first equality applies the two-operator open-leg exchange (`eq:z2int`) to the inner pair
`(j, i)`. The second equality compares `O^{[k]}_z O^{[i]}_y O^{[j]}_x |ψ_A⟩_{α,β}` against the
sequentially ordered creation `O^{[i]}_z O^{[j]}_y O^{[k]}_x |ψ_A⟩_{α,β}`: when `O^{[k]}_z` acts
last, it passes over both domain walls `e_{AB}` (at `j`) and `e_{BA}` (at `i`), acquiring
`c_{AB} c_{BA}` by `MPOTensor.GroupFamily.BlockActionData.IsDomainWallAction.pair`, while
`O^{[i]}_z O^{[k]}_y O^{[j]}_x |ψ_A⟩_{α,β}` acquires `c_{AB}` from exchanging `(k, j)`.
The same proof gives the finite-group triple-exchange relation with phases `B^g_{x,gx}` and
`B^g_{x,gx} B^g_{gx,g²x}`.

**Local fix (nondegenerate domain walls, blocked local action):** the regions between the sites
`k < j < i` and between `i` and the right cut exceed a fixed buffer supplied by
`IsDomainWallAction` and the residual nilpotency bounds; documented in
`docs/paper-gaps/gs24_domain_wall_nondegenerate.tex`. Together with `DomainWallHalfChain.lean`,
this resolves `docs/paper-gaps/gs24_domain_wall_half_string_gluing.tex`.

## Main results

* `MPOTensor.GroupFamily.BlockActionData.leftHalfOperator_triple_mulVec_openMPV`: generic
  double-exchange relation for three open-leg half-chain operators.
* `MPOTensor.GroupFamily.BlockActionData.wallHalfChain_triple_exchange_left`: `DWstat` for
  two-block domain-wall half-chain operators on `|ψ_A⟩`.
* `MPOTensor.GroupFamily.BlockActionData.groupWallHalfChain_triple_exchange`: triple-exchange
  relation for finite-group `g`-domain-wall half-chain operators on `|ψ_{A_x}⟩`.

## References
- [arXiv:2405.00439](https://arxiv.org/abs/2405.00439) -- Garre-Rubio, Schuch,
  *Fractional domain wall statistics in spin chains with anomalous symmetries*
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

variable {d D₁ : ℕ}

/-- An open chain `A₁^u e₁^i A₂^v e₂^j A₃^w` with two domain walls between three possibly
distinct blocks. -/
private noncomputable def twoStepChain {D_a D_b D_c k l n : ℕ}
    (A₁ : MPSTensor d D_a) (e₁ : Fin d → Matrix (Fin D_a) (Fin D_b) ℂ)
    (A₂ : MPSTensor d D_b) (e₂ : Fin d → Matrix (Fin D_b) (Fin D_c) ℂ)
    (A₃ : MPSTensor d D_c) (τ : Fin (k + 1 + l + 1 + n) → Fin d) :
    Matrix (Fin D_a) (Fin D_c) ℂ :=
  wallChain A₁ e₁ A₂ (fun j : Fin (k + 1 + l) ↦ τ (Fin.castAdd n (Fin.castAdd 1 j))) *
      e₂ (τ (Fin.castAdd n (Fin.natAdd (k + 1 + l) 0))) *
    Kraus.evalWord A₃ (List.ofFn fun j : Fin n ↦ τ (Fin.natAdd (k + 1 + l + 1) j))

/-- The physical action on a two-step domain-wall chain acts site by site. -/
private theorem physAct_twoStepChain {D_a D_b D_c k l n : ℕ} (T : MPOTensor d D₁)
    (A₁ : MPSTensor d D_a) (e₁ : Fin d → Matrix (Fin D_a) (Fin D_b) ℂ)
    (A₂ : MPSTensor d D_b) (e₂ : Fin d → Matrix (Fin D_b) (Fin D_c) ℂ)
    (A₃ : MPSTensor d D_c) (σ : Fin k → Fin d) (i : Fin d) (σ' : Fin l → Fin d) (j : Fin d)
    (σ'' : Fin n → Fin d) :
    physAct T (twoStepChain A₁ e₁ A₂ e₂ A₃) (wallSplit k l n (σ, i, σ', j, σ'')) =
      Kraus.evalWord (actTensor T A₁) (List.ofFn σ) * actRect T e₁ i *
          Kraus.evalWord (actTensor T A₂) (List.ofFn σ') * actRect T e₂ j *
        Kraus.evalWord (actTensor T A₃) (List.ofFn σ'') := by
  have h := physAct_append T
    (fun ρ : Fin (k + 1 + l + 1) → Fin d ↦
      wallChain A₁ e₁ A₂ (fun j : Fin (k + 1 + l) ↦ ρ (Fin.castAdd 1 j)) *
        e₂ (ρ (Fin.natAdd (k + 1 + l) 0)))
    (fun ρ : Fin n → Fin d ↦ Kraus.evalWord A₃ (List.ofFn ρ))
    (Fin.append (Fin.append (Fin.append σ ![i]) σ') ![j]) σ''
  have h' := physAct_append T (wallChain A₁ e₁ A₂) (fun ρ : Fin 1 → Fin d ↦ e₂ (ρ 0))
    (Fin.append (Fin.append σ ![i]) σ') ![j]
  rw [physAct_single, physAct_wallChain] at h'
  rw [physAct_evalWord, h'] at h
  exact h

/-- Moving the cut of a configuration from the first wall to the last wall. -/
private theorem halfConfig_cutConfig_eq_wallSplit {u v₁ v₂ r₁ Ny Nx L : ℕ}
    (hk : u + 1 + (v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx))) = L)
    (hi : (u + 1 + v₁ + 1 + v₂) + 1 + (r₁ + (Ny + Nx)) = L)
    (hassocK : (v₁ + 1 + v₂ + 1 + r₁) + (Ny + Nx) = v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx)))
    (p : Fin u → Fin d) (a : Fin d) (μ₁ : Fin v₁ → Fin d) (b : Fin d) (μ₂ : Fin v₂ → Fin d)
    (c : Fin d) (ν₁ : Fin r₁ → Fin d) (ν₂ : Fin Ny → Fin d) (ν₃ : Fin Nx → Fin d) :
    halfConfig hk (p, a, cutConfig hassocK (wallSplit v₁ v₂ r₁ (μ₁, b, μ₂, c, ν₁),
        Fin.append ν₂ ν₃)) =
      halfConfig hi (wallSplit u v₁ v₂ (p, a, μ₁, b, μ₂), c,
        Fin.append ν₁ (Fin.append ν₂ ν₃)) := by
  refine halfConfig_eq_halfConfig hk hi _ _ ?_
  rw [ofFn_cutConfig, List.ofFn_fin_append, List.ofFn_fin_append]
  simp only [wallSplit, Equiv.coe_fn_mk, List.ofFn_fin_append]
  simp [List.append_assoc]

/-- Moving the cut of a configuration from the first wall to the middle wall. -/
private theorem halfConfig_cutConfig_eq_halfSplit {u v₁ v₂ r₁ Ny Nx L : ℕ}
    (hk : u + 1 + (v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx))) = L)
    (hj : (u + 1 + v₁) + 1 + (v₂ + 1 + (r₁ + (Ny + Nx))) = L)
    (hassocK : (v₁ + 1 + v₂ + 1 + r₁) + (Ny + Nx) = v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx)))
    (hassocJ : (v₂ + 1 + r₁) + (Ny + Nx) = v₂ + 1 + (r₁ + (Ny + Nx)))
    (p : Fin u → Fin d) (a : Fin d) (μ₁ : Fin v₁ → Fin d) (b : Fin d) (μ₂ : Fin v₂ → Fin d)
    (c : Fin d) (ν₁ : Fin r₁ → Fin d) (ν₂ : Fin Ny → Fin d) (ν₃ : Fin Nx → Fin d) :
    halfConfig hk (p, a, cutConfig hassocK (wallSplit v₁ v₂ r₁ (μ₁, b, μ₂, c, ν₁),
        Fin.append ν₂ ν₃)) =
      halfConfig hj (halfSplit u v₁ (p, a, μ₁), b,
        cutConfig hassocJ (halfSplit v₂ r₁ (μ₂, c, ν₁), Fin.append ν₂ ν₃)) := by
  refine halfConfig_eq_halfConfig hk hj _ _ ?_
  rw [ofFn_cutConfig, ofFn_cutConfig, List.ofFn_fin_append]
  simp only [wallSplit, halfSplit, Equiv.coe_fn_mk, List.ofFn_fin_append]
  simp [List.append_assoc]

namespace GroupFamily

variable {G X : Type*} [Group G] {F : GroupFamily G (Fin d)} [MulAction G X] {D : X → ℕ}
  {A : (x : X) → MPSTensor d (D x)}

namespace BlockActionData

variable (ad : BlockActionData F A)

/-- One application of the group action, followed by a buffer of `Nx` sites. -/
private noncomputable def oneStepBuffer {g : G} {x y : X} (hxy : g • x = y) (Nx : ℕ) :
    (Fin Nx → Fin d) → Matrix (Fin (D y)) (Fin (F.bondDim g * D x)) ℂ := fun ν₃ ↦
  castIndex D hxy * ad.V g x * Kraus.evalWord (actTensor (F.tensor g) (A x)) (List.ofFn ν₃)

/-- Two successive applications of the group action, on buffers of `Ny` and `Nx` sites. -/
private noncomputable def twoStepBuffer {g : G} {x y z : X} (hxy : g • x = y) (hyz : g • y = z)
    (Ny Nx : ℕ) : (Fin (Ny + Nx) → Fin d) →
      Matrix (Fin (D z)) (Fin (F.bondDim g * (F.bondDim g * D x))) ℂ := fun ρ ↦
  castIndex D hyz * ad.V g y *
    Kraus.evalWord (actTensor (F.tensor g) (A y))
      (List.ofFn (fun j : Fin Ny ↦ ρ (Fin.castAdd Nx j))) *
    physAct (F.tensor g) (ad.oneStepBuffer hxy Nx) (fun j : Fin Nx ↦ ρ (Fin.natAdd Ny j))

/-- Action of `O^{[i]}_{b₂} O^{[j]}_{b₁}` on the open-leg state. -/
private theorem leftHalfOperator_mul_right_middle_apply
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {g : G} {x y z : X}
    {hxy : g • x = y} {hyz : g • y = z}
    {E : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ}
    {e₁ : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ}
    {e₂ : Fin d → Matrix (Fin (D y)) (Fin (D z)) ℂ}
    (hEx : ∀ a, leftAct E (A x) a = e₁ a * (castIndex D hxy * ad.V g x))
    (hEy : ∀ a, leftAct E (A y) a = e₂ a * (castIndex D hyz * ad.V g y))
    {u v₁ v₂ r₁ Ny Nx L : ℕ} (hNy : F.bondDim g * D y ≤ Ny) (hNx : F.bondDim g * D x ≤ Nx)
    (hi : (u + 1 + v₁ + 1 + v₂) + 1 + (r₁ + (Ny + Nx)) = L)
    (hj : (u + 1 + v₁) + 1 + (v₂ + 1 + (r₁ + (Ny + Nx))) = L)
    (hk : u + 1 + (v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx))) = L)
    (hassocK : (v₁ + 1 + v₂ + 1 + r₁) + (Ny + Nx) = v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx)))
    (b₂ b₁ : Fin (F.bondDim g)) (α β : Fin (D x))
    (p : Fin u → Fin d) (a : Fin d) (μ₁ : Fin v₁ → Fin d) (b : Fin d) (μ₂ : Fin v₂ → Fin d)
    (c : Fin d) (ν₁ : Fin r₁ → Fin d) (ν₂ : Fin Ny → Fin d) (ν₃ : Fin Nx → Fin d) :
    ((leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁ + 1 + v₂) (r₁ + (Ny + Nx)) hi *
        leftHalfOperator (F.tensor g) E b₁ (u + 1 + v₁) (v₂ + 1 + (r₁ + (Ny + Nx))) hj) *ᵥ
        openMPV (A x) α β)
      (halfConfig hk (p, a, cutConfig hassocK (wallSplit v₁ v₂ r₁ (μ₁, b, μ₂, c, ν₁),
        Fin.append ν₂ ν₃))) =
    (Kraus.evalWord (A x) (List.ofFn p) * A x a *
      (twoStepChain (A x) e₁ (A y) e₂ (A z) (wallSplit v₁ v₂ r₁ (μ₁, b, μ₂, c, ν₁)) *
        ad.twoStepBuffer hxy hyz Ny Nx (Fin.append ν₂ ν₃)))
      α (finProdFinEquiv (b₂, finProdFinEquiv (b₁, β))) := by
  rw [← Matrix.mulVec_mulVec, halfConfig_cutConfig_eq_wallSplit hk hi hassocK]
  have hρeq : (r₁ + Ny) + Nx = r₁ + (Ny + Nx) := by omega
  have hψ : ∀ P' c' ρ,
      (leftHalfOperator (F.tensor g) E b₁ (u + 1 + v₁) (v₂ + 1 + (r₁ + (Ny + Nx))) hj *ᵥ
        openMPV (A x) α β) (halfConfig hi (P', c', ρ)) =
      (Kraus.evalWord (A x) (List.ofFn (fun j : Fin u ↦
          P' (Fin.castAdd v₂ (Fin.castAdd 1 (Fin.castAdd v₁ (Fin.castAdd 1 j)))))) *
        A x (P' (Fin.castAdd v₂ (Fin.castAdd 1 (Fin.castAdd v₁ (Fin.natAdd u 0))))) *
        Kraus.evalWord (A x) (List.ofFn (fun j : Fin v₁ ↦
          P' (Fin.castAdd v₂ (Fin.castAdd 1 (Fin.natAdd (u + 1) j))))) *
        e₁ (P' (Fin.castAdd v₂ (Fin.natAdd (u + 1 + v₁) 0))) *
        Kraus.evalWord (A y) (List.ofFn (fun j : Fin v₂ ↦
          P' (Fin.natAdd (u + 1 + v₁ + 1) j))) *
        A y c' *
        (Kraus.evalWord (A y) (List.ofFn ((cutConfig hρeq).symm ρ).1) *
          (ad.oneStepBuffer hxy Nx) ((cutConfig hρeq).symm ρ).2))
        α (finProdFinEquiv (b₁, β)) := by
    intro P' c' ρ
    obtain ⟨⟨p', a', μ₁', b', μ₂'⟩, rfl⟩ := (wallSplit u v₁ v₂).surjective P'
    obtain ⟨⟨ρ₁, ρ₂⟩, rfl⟩ := (cutConfig hρeq).surjective ρ
    have hj' : (u + 1 + v₁) + 1 + ((v₂ + 1 + (r₁ + Ny)) + Nx) = L := by omega
    rw [leftHalfOperator_congr_right b₁ (by omega) hj hj']
    have hcfg : halfConfig hi (wallSplit u v₁ v₂ (p', a', μ₁', b', μ₂'), c',
          cutConfig hρeq (ρ₁, ρ₂)) =
        halfConfig hj' (halfSplit u v₁ (p', a', μ₁'), b',
          Fin.append (halfSplit v₂ (r₁ + Ny) (μ₂', c', ρ₁)) ρ₂) := by
      refine halfConfig_eq_halfConfig hi hj' _ _ ?_
      rw [ofFn_cutConfig, List.ofFn_fin_append]
      simp only [wallSplit, halfSplit, Equiv.coe_fn_mk, List.ofFn_fin_append]
      simp [List.append_assoc]
    rw [hcfg, ad.leftHalfOperator_mulVec_openMPV_apply hperm hxy hEx hj' (by omega),
      Equiv.symm_apply_apply]
    simp only [wallSplit, halfSplit, Equiv.coe_fn_mk, List.ofFn_fin_append]
    simp [Kraus.evalWord_append, Kraus.evalWord_cons, Matrix.mul_assoc, oneStepBuffer]
  rw [leftHalfOperator_mulVec_entry _ _ _ hi _ _ _ _ _ _ hψ, hEy]
  have hfin : Fin.append ν₁ (Fin.append ν₂ ν₃) = cutConfig hρeq (Fin.append ν₁ ν₂, ν₃) := by
    apply List.ofFn_injective
    rw [ofFn_cutConfig]
    simp [List.ofFn_fin_append, List.append_assoc]
  rw [hfin, physAct_cutConfig _ hρeq (fun ν ↦ Kraus.evalWord (A y) (List.ofFn ν))
    (ad.oneStepBuffer hxy Nx),
    physAct_evalWord, List.ofFn_fin_append]
  have habs := congrArg (fun M ↦ M * physAct (F.tensor g) (ad.oneStepBuffer hxy Nx) ν₃)
    (ad.V_mul_evalWord_append_of_right_buffer hperm hyz (List.ofFn ν₁) (List.ofFn ν₂)
      (by simp only [List.length_ofFn]; omega))
  simp only [Matrix.mul_assoc] at habs ⊢
  rw [habs]
  simp [twoStepChain, wallChain, wallSplit, twoStepBuffer, Matrix.mul_assoc]

/-- Action of `O^{[j]}_{b₂} O^{[k]}_{b₁}` on the open-leg state. -/
private theorem leftHalfOperator_mul_middle_left_apply
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {g : G} {x y z : X}
    {hxy : g • x = y} {hyz : g • y = z}
    {E : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ}
    {e₁ : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ}
    {e₂ : Fin d → Matrix (Fin (D y)) (Fin (D z)) ℂ}
    (hEx : ∀ a, leftAct E (A x) a = e₁ a * (castIndex D hxy * ad.V g x))
    (hEy : ∀ a, leftAct E (A y) a = e₂ a * (castIndex D hyz * ad.V g y))
    {u v₁ v₂ r₁ Ny Nx L : ℕ} (hNy : F.bondDim g * D y ≤ Ny) (hNx : F.bondDim g * D x ≤ Nx)
    (hi : (u + 1 + v₁ + 1 + v₂) + 1 + (r₁ + (Ny + Nx)) = L)
    (hj : (u + 1 + v₁) + 1 + (v₂ + 1 + (r₁ + (Ny + Nx))) = L)
    (hk : u + 1 + (v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx))) = L)
    (hassocK : (v₁ + 1 + v₂ + 1 + r₁) + (Ny + Nx) = v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx)))
    (hassocJ : (v₂ + 1 + r₁) + (Ny + Nx) = v₂ + 1 + (r₁ + (Ny + Nx)))
    (b₂ b₁ : Fin (F.bondDim g)) (α β : Fin (D x))
    (p : Fin u → Fin d) (a : Fin d) (μ₁ : Fin v₁ → Fin d) (b : Fin d) (μ₂ : Fin v₂ → Fin d)
    (c : Fin d) (ν₁ : Fin r₁ → Fin d) (ν₂ : Fin Ny → Fin d) (ν₃ : Fin Nx → Fin d) :
    ((leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁) (v₂ + 1 + (r₁ + (Ny + Nx))) hj *
        leftHalfOperator (F.tensor g) E b₁ u (v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx))) hk) *ᵥ
        openMPV (A x) α β)
      (halfConfig hi (wallSplit u v₁ v₂ (p, a, μ₁, b, μ₂), c,
        Fin.append ν₁ (Fin.append ν₂ ν₃))) =
    (Kraus.evalWord (A x) (List.ofFn p) * e₁ a * Kraus.evalWord (A y) (List.ofFn μ₁) * e₂ b *
      Kraus.evalWord (A z) (List.ofFn μ₂) * A z c *
      (Kraus.evalWord (A z) (List.ofFn ν₁) * ad.twoStepBuffer hxy hyz Ny Nx (Fin.append ν₂ ν₃)))
      α (finProdFinEquiv (b₂, finProdFinEquiv (b₁, β))) := by
  rw [← Matrix.mulVec_mulVec, ← halfConfig_cutConfig_eq_wallSplit hk hi hassocK,
    halfConfig_cutConfig_eq_halfSplit hk hj hassocK hassocJ]
  have hρeq : (v₂ + 1 + r₁ + Ny) + Nx = v₂ + 1 + (r₁ + (Ny + Nx)) := by omega
  have hψ : ∀ P' b' ρ,
      (leftHalfOperator (F.tensor g) E b₁ u (v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx))) hk *ᵥ
        openMPV (A x) α β) (halfConfig hj (P', b', ρ)) =
      (wallChain (A x) e₁ (A y) P' * A y b' *
        (Kraus.evalWord (A y) (List.ofFn ((cutConfig hρeq).symm ρ).1) *
          (ad.oneStepBuffer hxy Nx) ((cutConfig hρeq).symm ρ).2))
        α (finProdFinEquiv (b₁, β)) := by
    intro P' b' ρ
    obtain ⟨⟨p', a', μ₁'⟩, rfl⟩ := (halfSplit u v₁).surjective P'
    obtain ⟨⟨ρ₁, ρ₂⟩, rfl⟩ := (cutConfig hρeq).surjective ρ
    have hk' : u + 1 + ((v₁ + 1 + (v₂ + 1 + r₁ + Ny)) + Nx) = L := by omega
    rw [leftHalfOperator_congr_right b₁ (by omega) hk hk']
    have hcfg : halfConfig hj (halfSplit u v₁ (p', a', μ₁'), b', cutConfig hρeq (ρ₁, ρ₂)) =
        halfConfig hk' (p', a',
          Fin.append (halfSplit v₁ (v₂ + 1 + r₁ + Ny) (μ₁', b', ρ₁)) ρ₂) := by
      refine halfConfig_eq_halfConfig hj hk' _ _ ?_
      rw [ofFn_cutConfig, List.ofFn_fin_append]
      simp only [halfSplit, Equiv.coe_fn_mk, List.ofFn_fin_append]
      simp [List.append_assoc]
    rw [hcfg, ad.leftHalfOperator_mulVec_openMPV_apply hperm hxy hEx hk' (by omega),
      Equiv.symm_apply_apply]
    simp only [halfSplit, Equiv.coe_fn_mk, wallChain_append, List.ofFn_fin_append]
    simp [Kraus.evalWord_append, Kraus.evalWord_cons, Matrix.mul_assoc, oneStepBuffer]
  rw [leftHalfOperator_mulVec_entry _ _ _ hj _ _ _ _ _ _ hψ, hEy]
  have hfin : cutConfig hassocJ (halfSplit v₂ r₁ (μ₂, c, ν₁), Fin.append ν₂ ν₃) =
      cutConfig hρeq (Fin.append (halfSplit v₂ r₁ (μ₂, c, ν₁)) ν₂, ν₃) := by
    apply List.ofFn_injective
    rw [ofFn_cutConfig, ofFn_cutConfig]
    simp [List.ofFn_fin_append, List.append_assoc]
  rw [hfin, physAct_cutConfig _ hρeq (fun ν ↦ Kraus.evalWord (A y) (List.ofFn ν))
    (ad.oneStepBuffer hxy Nx),
    physAct_evalWord, List.ofFn_fin_append]
  have habs := congrArg (fun M ↦ M * physAct (F.tensor g) (ad.oneStepBuffer hxy Nx) ν₃)
    (ad.V_mul_evalWord_append_of_right_buffer hperm hyz
      (List.ofFn (halfSplit v₂ r₁ (μ₂, c, ν₁))) (List.ofFn ν₂)
      (by simp only [List.length_ofFn]; omega))
  simp only [Matrix.mul_assoc] at habs ⊢
  rw [habs]
  simp only [halfSplit, Equiv.coe_fn_mk, wallChain_append, List.ofFn_fin_append]
  simp [Kraus.evalWord_append, Kraus.evalWord_cons, twoStepBuffer, Matrix.mul_assoc]

/-- **Triple-operator comparison against sequential creation** for sites `k < j < i`:
`O^{[k]}_{b₃} O^{[i]}_{b₂} O^{[j]}_{b₁} |ψ_{A_x}⟩_{α,β}` equals
`(c₁ * c₂) • O^{[i]}_{b₃} O^{[j]}_{b₂} O^{[k]}_{b₁} |ψ_{A_x}⟩_{α,β}`. -/
private theorem leftHalfOperator_triple_crossing_eq
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {g : G} {x y z w : X}
    {hxy : g • x = y} {hyz : g • y = z} {hzw : g • z = w}
    {E : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ}
    {e₁ : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ}
    {e₂ : Fin d → Matrix (Fin (D y)) (Fin (D z)) ℂ}
    {e₃ : Fin d → Matrix (Fin (D z)) (Fin (D w)) ℂ} {c₁ c₂ : ℂ}
    (hEx : ∀ a, leftAct E (A x) a = e₁ a * (castIndex D hxy * ad.V g x))
    (hEy : ∀ a, leftAct E (A y) a = e₂ a * (castIndex D hyz * ad.V g y))
    (hEz : ∀ a, leftAct E (A z) a = e₃ a * (castIndex D hzw * ad.V g z))
    (he₁ : ad.IsDomainWallAction g hxy hyz e₁ e₂ c₁)
    (he₂ : ad.IsDomainWallAction g hyz hzw e₂ e₃ c₂) :
    ∃ N : ℕ, ∀ (u v₁ v₂ r L : ℕ)
      (hi : (u + 1 + v₁ + 1 + v₂) + 1 + r = L)
      (hj : (u + 1 + v₁) + 1 + (v₂ + 1 + r) = L)
      (hk : u + 1 + (v₁ + 1 + v₂ + 1 + r) = L),
      N ≤ v₁ → N ≤ v₂ → N ≤ r →
      ∀ (b₃ b₂ b₁ : Fin (F.bondDim g)) (α β : Fin (D x)),
      (leftHalfOperator (F.tensor g) E b₃ u (v₁ + 1 + v₂ + 1 + r) hk *
          leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁ + 1 + v₂) r hi *
          leftHalfOperator (F.tensor g) E b₁ (u + 1 + v₁) (v₂ + 1 + r) hj) *ᵥ
          openMPV (A x) α β =
        (c₁ * c₂) • ((leftHalfOperator (F.tensor g) E b₃ (u + 1 + v₁ + 1 + v₂) r hi *
          leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁) (v₂ + 1 + r) hj *
          leftHalfOperator (F.tensor g) E b₁ u (v₁ + 1 + v₂ + 1 + r) hk) *ᵥ
            openMPV (A x) α β) := by
  obtain ⟨Npair, Hpair⟩ := IsDomainWallAction.pair hperm he₁ he₂
  set Nx := F.bondDim g * D x
  set Ny := F.bondDim g * D y
  set Nz := F.bondDim g * D z
  set M := Npair + Nz
  have hredZ := isReduction_castIndex (ad.isReduction g z) hzw
  have hbndZ := isReductionResidualNilpotencyBound_castIndex
    ((ad.isReduction g z).bondDim_isReductionResidualNilpotencyBound
      ((hperm g z).sameMPV₂Pos_actTensor (MPTensor.SameMPV₂Pos.refl _))) hzw
  refine ⟨2 * M + 1 + Ny + Nx, fun u v₁ v₂ r L hi hj hk hv₁ hv₂ hr b₃ b₂ b₁ α β ↦ ?_⟩
  obtain ⟨r₁, rfl⟩ : ∃ r₁, r = r₁ + (Ny + Nx) := ⟨r - (Ny + Nx), by omega⟩
  let R₂ := ad.twoStepBuffer hxy hyz Ny Nx
  have hassocK : (v₁ + 1 + v₂ + 1 + r₁) + (Ny + Nx) = v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx)) := by
    omega
  have hassocJ : (v₂ + 1 + r₁) + (Ny + Nx) = v₂ + 1 + (r₁ + (Ny + Nx)) := by omega
  -- Compare the two triple products pointwise
  funext τ
  obtain ⟨⟨p, a, μr⟩, rfl⟩ := (halfConfig hk).surjective τ
  obtain ⟨⟨μw, ν₂₃⟩, rfl⟩ := (cutConfig hassocK).surjective μr
  obtain ⟨⟨μ₁, b, μ₂, c, ν₁⟩, rfl⟩ := (wallSplit v₁ v₂ r₁).surjective μw
  obtain ⟨⟨ν₂, ν₃⟩, rfl⟩ := (Fin.appendEquiv Ny Nx).surjective ν₂₃
  change ((leftHalfOperator (F.tensor g) E b₃ u (v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx))) hk *
      leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁ + 1 + v₂) (r₁ + (Ny + Nx)) hi *
      leftHalfOperator (F.tensor g) E b₁ (u + 1 + v₁) (v₂ + 1 + (r₁ + (Ny + Nx))) hj) *ᵥ
      openMPV (A x) α β)
      (halfConfig hk (p, a, cutConfig hassocK (wallSplit v₁ v₂ r₁ (μ₁, b, μ₂, c, ν₁),
        Fin.append ν₂ ν₃))) =
    ((c₁ * c₂) • ((leftHalfOperator (F.tensor g) E b₃ (u + 1 + v₁ + 1 + v₂) (r₁ + (Ny + Nx)) hi *
      leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁) (v₂ + 1 + (r₁ + (Ny + Nx))) hj *
      leftHalfOperator (F.tensor g) E b₁ u (v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx))) hk) *ᵥ
      openMPV (A x) α β))
      (halfConfig hk (p, a, cutConfig hassocK (wallSplit v₁ v₂ r₁ (μ₁, b, μ₂, c, ν₁),
        Fin.append ν₂ ν₃)))
  rw [Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  conv_rhs => rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  have hψL' : ∀ p' a' ρ,
      ((leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁ + 1 + v₂) (r₁ + (Ny + Nx)) hi *
          leftHalfOperator (F.tensor g) E b₁ (u + 1 + v₁) (v₂ + 1 + (r₁ + (Ny + Nx))) hj) *ᵥ
          openMPV (A x) α β) (halfConfig hk (p', a', ρ)) =
      (Kraus.evalWord (A x) (List.ofFn p') * A x a' *
        (twoStepChain (A x) e₁ (A y) e₂ (A z) ((cutConfig hassocK).symm ρ).1 *
          R₂ ((cutConfig hassocK).symm ρ).2))
        α (finProdFinEquiv (b₂, finProdFinEquiv (b₁, β))) := by
    intro p' a' ρ
    obtain ⟨⟨ρ₁, ρ₂⟩, rfl⟩ := (cutConfig hassocK).surjective ρ
    obtain ⟨⟨μ₁', b', μ₂', c', ν₁'⟩, rfl⟩ := (wallSplit v₁ v₂ r₁).surjective ρ₁
    obtain ⟨⟨ν₂', ν₃'⟩, rfl⟩ := (Fin.appendEquiv Ny Nx).surjective ρ₂
    change ((leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁ + 1 + v₂) (r₁ + (Ny + Nx)) hi *
        leftHalfOperator (F.tensor g) E b₁ (u + 1 + v₁) (v₂ + 1 + (r₁ + (Ny + Nx))) hj) *ᵥ
        openMPV (A x) α β)
      (halfConfig hk (p', a', cutConfig hassocK (wallSplit v₁ v₂ r₁ (μ₁', b', μ₂', c', ν₁'),
        Fin.append ν₂' ν₃'))) = _
    rw [ad.leftHalfOperator_mul_right_middle_apply hperm hEx hEy le_rfl le_rfl hi hj hk hassocK,
      Equiv.symm_apply_apply]
    rfl
  have hLHS :
      (leftHalfOperator (F.tensor g) E b₃ u (v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx))) hk *ᵥ
        ((leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁ + 1 + v₂) (r₁ + (Ny + Nx)) hi *
          leftHalfOperator (F.tensor g) E b₁ (u + 1 + v₁) (v₂ + 1 + (r₁ + (Ny + Nx))) hj) *ᵥ
          openMPV (A x) α β))
        (halfConfig hk (p, a, cutConfig hassocK (wallSplit v₁ v₂ r₁ (μ₁, b, μ₂, c, ν₁),
          Fin.append ν₂ ν₃))) =
      (Kraus.evalWord (A x) (List.ofFn p) * e₁ a *
        (castIndex D hxy * ad.V g x *
          (Kraus.evalWord (actTensor (F.tensor g) (A x)) (List.ofFn μ₁) *
            actRect (F.tensor g) e₁ b *
            Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn μ₂) *
            actRect (F.tensor g) e₂ c *
            Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn ν₁)) *
          physAct (F.tensor g) R₂ (Fin.append ν₂ ν₃)))
        α (finProdFinEquiv (b₃, finProdFinEquiv (b₂, finProdFinEquiv (b₁, β)))) := by
    rw [leftHalfOperator_mulVec_entry _ _ _ hk _ _ _ _ _ _ hψL', hEx,
      physAct_cutConfig _ hassocK (twoStepChain (A x) e₁ (A y) e₂ (A z)) R₂,
      physAct_twoStepChain]
    simp only [Matrix.mul_assoc]
  have hψR' : ∀ P' c' ρ,
      ((leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁) (v₂ + 1 + (r₁ + (Ny + Nx))) hj *
          leftHalfOperator (F.tensor g) E b₁ u (v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx))) hk) *ᵥ
          openMPV (A x) α β) (halfConfig hi (P', c', ρ)) =
      (twoStepChain (A x) e₁ (A y) e₂ (A z) P' * A z c' *
        (Kraus.evalWord (A z) (List.ofFn (fun j : Fin r₁ ↦ ρ (Fin.castAdd (Ny + Nx) j))) *
          R₂ (fun j : Fin (Ny + Nx) ↦ ρ (Fin.natAdd r₁ j))))
        α (finProdFinEquiv (b₂, finProdFinEquiv (b₁, β))) := by
    intro P' c' ρ
    obtain ⟨⟨p', a', μ₁', b', μ₂'⟩, rfl⟩ := (wallSplit u v₁ v₂).surjective P'
    obtain ⟨⟨ν₁', ν₂₃'⟩, rfl⟩ := (Fin.appendEquiv r₁ (Ny + Nx)).surjective ρ
    obtain ⟨⟨ν₂', ν₃'⟩, rfl⟩ := (Fin.appendEquiv Ny Nx).surjective ν₂₃'
    change ((leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁) (v₂ + 1 + (r₁ + (Ny + Nx))) hj *
        leftHalfOperator (F.tensor g) E b₁ u (v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx))) hk) *ᵥ
        openMPV (A x) α β)
      (halfConfig hi (wallSplit u v₁ v₂ (p', a', μ₁', b', μ₂'), c',
        Fin.append ν₁' (Fin.append ν₂' ν₃'))) = _
    rw [ad.leftHalfOperator_mul_middle_left_apply hperm hEx hEy le_rfl le_rfl hi hj hk hassocK
      hassocJ]
    simp [twoStepChain, wallChain, wallSplit, Matrix.mul_assoc]
    rfl
  have hRHS :
      (leftHalfOperator (F.tensor g) E b₃ (u + 1 + v₁ + 1 + v₂) (r₁ + (Ny + Nx)) hi *ᵥ
        ((leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁) (v₂ + 1 + (r₁ + (Ny + Nx))) hj *
          leftHalfOperator (F.tensor g) E b₁ u (v₁ + 1 + v₂ + 1 + (r₁ + (Ny + Nx))) hk) *ᵥ
          openMPV (A x) α β))
        (halfConfig hk (p, a, cutConfig hassocK (wallSplit v₁ v₂ r₁ (μ₁, b, μ₂, c, ν₁),
          Fin.append ν₂ ν₃))) =
      (Kraus.evalWord (A x) (List.ofFn p) * e₁ a * Kraus.evalWord (A y) (List.ofFn μ₁) * e₂ b *
        Kraus.evalWord (A z) (List.ofFn μ₂) * e₃ c *
        (castIndex D hzw * ad.V g z *
          Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn ν₁) *
          physAct (F.tensor g) R₂ (Fin.append ν₂ ν₃)))
        α (finProdFinEquiv (b₃, finProdFinEquiv (b₂, finProdFinEquiv (b₁, β)))) := by
    rw [halfConfig_cutConfig_eq_wallSplit hk hi hassocK, leftHalfOperator_mulVec_entry _ _ _ hi
      _ _ _ _ _ _ hψR', hEz,
      physAct_append _ (fun ν ↦ Kraus.evalWord (A z) (List.ofFn ν)) R₂, physAct_evalWord]
    simp [twoStepChain, wallChain, wallSplit, Matrix.mul_assoc]
  -- Split `List.ofFn ν₁` into exterior and central buffers and apply `IsDomainWallAction.pair`
  obtain ⟨p_r, c_r, q_r, hν₁, hp_r, hq_r, hc_r⟩ :=
    (List.ofFn ν₁).exists_append_append_of_two_mul_lt (M := M) (by simp; omega)
  have hext := hredZ.evalWord_mul_reduced_exterior_eq_evalWord_append hbndZ p_r c_r q_r hc_r
    (by omega) (by omega)
  have habs := ad.V_mul_evalWord_append_of_right_buffer hperm hzw (p_r ++ c_r) q_r (by omega)
  have hpair := Hpair (List.ofFn μ₁) (List.ofFn μ₂) p_r b c
    (by simp; omega) (by simp; omega) (by omega)
  rw [hLHS, hRHS, hν₁]
  conv_lhs => rw [← hext]
  conv_rhs => rw [habs]
  have hcore :
      castIndex D hxy * ad.V g x *
        (Kraus.evalWord (actTensor (F.tensor g) (A x)) (List.ofFn μ₁) *
          actRect (F.tensor g) e₁ b *
          Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn μ₂) *
          actRect (F.tensor g) e₂ c *
          (Kraus.evalWord (actTensor (F.tensor g) (A z)) p_r *
            (ad.W g z * castIndex D hzw.symm) * Kraus.evalWord (A w) c_r *
            (castIndex D hzw * ad.V g z) * Kraus.evalWord (actTensor (F.tensor g) (A z)) q_r)) =
      (c₁ * c₂) • (Kraus.evalWord (A y) (List.ofFn μ₁) * e₂ b *
        Kraus.evalWord (A z) (List.ofFn μ₂) * e₃ c * Kraus.evalWord (A w) (p_r ++ c_r) *
        (castIndex D hzw * ad.V g z) * Kraus.evalWord (actTensor (F.tensor g) (A z)) q_r) := by
    calc _ = (castIndex D hxy * (ad.V g x *
          (Kraus.evalWord (actTensor (F.tensor g) (A x)) (List.ofFn μ₁) *
            actRect (F.tensor g) e₁ b *
            Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn μ₂) *
            actRect (F.tensor g) e₂ c *
            Kraus.evalWord (actTensor (F.tensor g) (A z)) p_r) *
          ad.W g z) * castIndex D hzw.symm) *
        (Kraus.evalWord (A w) c_r * (castIndex D hzw * ad.V g z) *
          Kraus.evalWord (actTensor (F.tensor g) (A z)) q_r) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hpair, Kraus.evalWord_append]
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have key := congrArg (fun X ↦ (Kraus.evalWord (A x) (List.ofFn p) * e₁ a * X *
    physAct (F.tensor g) R₂ (Fin.append ν₂ ν₃)) α
      (finProdFinEquiv (b₃, finProdFinEquiv (b₂, finProdFinEquiv (b₁, β))))) hcore
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_assoc] at key ⊢
  exact key

/-- **Generic triple-operator exchange (`DWstat`)** (arXiv:2405.00439, `DWstat`,
`Papers/2405.00439/MPU-DW.tex` lines 1659--1663): for sites `k < j < i` separated from each
other and from the right cut by a fixed buffer, the two successive exchanges hold:
`O^{[k]}_{b₃} O^{[j]}_{b₂} O^{[i]}_{b₁} |ψ_{A_x}⟩_{α,β}`
`= c₁ • O^{[k]}_{b₃} O^{[i]}_{b₂} O^{[j]}_{b₁} |ψ_{A_x}⟩_{α,β}` and
`O^{[k]}_{b₃} O^{[i]}_{b₂} O^{[j]}_{b₁} |ψ_{A_x}⟩_{α,β}`
`= c₂ • O^{[i]}_{b₃} O^{[k]}_{b₂} O^{[j]}_{b₁} |ψ_{A_x}⟩_{α,β}`
(which combine to the double-exchange factor `c₁ * c₂`). -/
theorem leftHalfOperator_triple_mulVec_openMPV
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {g : G} {x y z w : X}
    {hxy : g • x = y} {hyz : g • y = z} {hzw : g • z = w}
    {E : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ}
    {e₁ : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ}
    {e₂ : Fin d → Matrix (Fin (D y)) (Fin (D z)) ℂ}
    {e₃ : Fin d → Matrix (Fin (D z)) (Fin (D w)) ℂ} {c₁ c₂ : ℂ}
    (hEx : ∀ a, leftAct E (A x) a = e₁ a * (castIndex D hxy * ad.V g x))
    (hEy : ∀ a, leftAct E (A y) a = e₂ a * (castIndex D hyz * ad.V g y))
    (hEz : ∀ a, leftAct E (A z) a = e₃ a * (castIndex D hzw * ad.V g z))
    (he₁ : ad.IsDomainWallAction g hxy hyz e₁ e₂ c₁)
    (he₂ : ad.IsDomainWallAction g hyz hzw e₂ e₃ c₂) :
    ∃ N : ℕ, ∀ (u v₁ v₂ r L : ℕ)
      (hi : (u + 1 + v₁ + 1 + v₂) + 1 + r = L)
      (hj : (u + 1 + v₁) + 1 + (v₂ + 1 + r) = L)
      (hk : u + 1 + (v₁ + 1 + v₂ + 1 + r) = L),
      N ≤ v₁ → N ≤ v₂ → N ≤ r →
      ∀ (b₃ b₂ b₁ : Fin (F.bondDim g)) (α β : Fin (D x)),
      (leftHalfOperator (F.tensor g) E b₃ u (v₁ + 1 + v₂ + 1 + r) hk *
          leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁) (v₂ + 1 + r) hj *
          leftHalfOperator (F.tensor g) E b₁ (u + 1 + v₁ + 1 + v₂) r hi) *ᵥ
          openMPV (A x) α β =
        c₁ • ((leftHalfOperator (F.tensor g) E b₃ u (v₁ + 1 + v₂ + 1 + r) hk *
          leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁ + 1 + v₂) r hi *
          leftHalfOperator (F.tensor g) E b₁ (u + 1 + v₁) (v₂ + 1 + r) hj) *ᵥ
            openMPV (A x) α β) ∧
      (leftHalfOperator (F.tensor g) E b₃ u (v₁ + 1 + v₂ + 1 + r) hk *
          leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁ + 1 + v₂) r hi *
          leftHalfOperator (F.tensor g) E b₁ (u + 1 + v₁) (v₂ + 1 + r) hj) *ᵥ
          openMPV (A x) α β =
        c₂ • ((leftHalfOperator (F.tensor g) E b₃ (u + 1 + v₁ + 1 + v₂) r hi *
          leftHalfOperator (F.tensor g) E b₂ u (v₁ + 1 + v₂ + 1 + r) hk *
          leftHalfOperator (F.tensor g) E b₁ (u + 1 + v₁) (v₂ + 1 + r) hj) *ᵥ
            openMPV (A x) α β) := by
  obtain ⟨N₂, H₂⟩ := ad.leftHalfOperator_mul_leftHalfOperator_mulVec_openMPV hperm hEx hEy he₁
  obtain ⟨N₃, H₃⟩ := ad.leftHalfOperator_triple_crossing_eq hperm hEx hEy hEz he₁ he₂
  refine ⟨N₂ + N₃, fun u v₁ v₂ r L hi hj hk hv₁ hv₂ hr b₃ b₂ b₁ α β ↦ ⟨?_, ?_⟩⟩
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      H₂ (u + 1 + v₁) v₂ r L hi hj (by omega) (by omega) b₂ b₁ α β,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  · have hswap := H₂ u v₁ (v₂ + 1 + r) L hj (by omega) (by omega) (by omega) b₂ b₁ α β
    rw [leftHalfOperator_congr_right b₂ (by omega) (by omega) hk,
      leftHalfOperator_congr_right b₁ (by omega) (by omega) hk] at hswap
    rw [H₃ u v₁ v₂ r L hi hj hk (by omega) (by omega) (by omega) b₃ b₂ b₁ α β]
    conv_rhs =>
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hswap, Matrix.mulVec_smul, smul_smul,
        mul_comm c₂ c₁, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]

/-- **Double exchange of three domain-wall half-chain operators (`DWstat`)** (arXiv:2405.00439,
`DWstat`, `Papers/2405.00439/MPU-DW.tex` lines 1659--1663): for sites `k < j < i` separated
from each other and from the right cut by a fixed buffer,
`O^{[k]}_z O^{[j]}_y O^{[i]}_x |ψ_A⟩_{α,β} = c_{AB} O^{[k]}_z O^{[i]}_y O^{[j]}_x |ψ_A⟩_{α,β}`
`= (c_{AB} c_{BA}) O^{[i]}_z O^{[k]}_y O^{[j]}_x |ψ_A⟩_{α,β}`. -/
theorem wallHalfChain_triple_exchange_left
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {g : G} {x y : X}
    {hxy : g • x = y} {hyx : g • y = x}
    {Âx : Fin d → Matrix (Fin (D x)) (Fin (D x)) ℂ}
    {Ây : Fin d → Matrix (Fin (D y)) (Fin (D y)) ℂ}
    {eAB : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ}
    {eBA : Fin d → Matrix (Fin (D y)) (Fin (D x)) ℂ}
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {cAB cBA : ℂ}
    (hAB : ad.IsDomainWallAction g hxy hyx eAB eBA cAB)
    (hBA : ad.IsDomainWallAction g hyx hxy eBA eAB cBA) :
    ∃ N : ℕ, ∀ (u v₁ v₂ r L : ℕ)
      (hi : (u + 1 + v₁ + 1 + v₂) + 1 + r = L)
      (hj : (u + 1 + v₁) + 1 + (v₂ + 1 + r) = L)
      (hk : u + 1 + (v₁ + 1 + v₂ + 1 + r) = L),
      N ≤ v₁ → N ≤ v₂ → N ≤ r →
      ∀ (bz by_ bx : Fin (F.bondDim g)) (α β : Fin (D x)),
      (ad.wallHalfChain g hxy hyx Âx Ây eAB eBA bz u (v₁ + 1 + v₂ + 1 + r) hk *
          ad.wallHalfChain g hxy hyx Âx Ây eAB eBA by_ (u + 1 + v₁) (v₂ + 1 + r) hj *
          ad.wallHalfChain g hxy hyx Âx Ây eAB eBA bx (u + 1 + v₁ + 1 + v₂) r hi) *ᵥ
          openMPV (A x) α β =
        cAB • ((ad.wallHalfChain g hxy hyx Âx Ây eAB eBA bz u (v₁ + 1 + v₂ + 1 + r) hk *
          ad.wallHalfChain g hxy hyx Âx Ây eAB eBA by_ (u + 1 + v₁ + 1 + v₂) r hi *
          ad.wallHalfChain g hxy hyx Âx Ây eAB eBA bx (u + 1 + v₁) (v₂ + 1 + r) hj) *ᵥ
            openMPV (A x) α β) ∧
      (ad.wallHalfChain g hxy hyx Âx Ây eAB eBA bz u (v₁ + 1 + v₂ + 1 + r) hk *
          ad.wallHalfChain g hxy hyx Âx Ây eAB eBA by_ (u + 1 + v₁) (v₂ + 1 + r) hj *
          ad.wallHalfChain g hxy hyx Âx Ây eAB eBA bx (u + 1 + v₁ + 1 + v₂) r hi) *ᵥ
          openMPV (A x) α β =
        (cAB * cBA) • ((ad.wallHalfChain g hxy hyx Âx Ây eAB eBA bz (u + 1 + v₁ + 1 + v₂) r hi *
          ad.wallHalfChain g hxy hyx Âx Ây eAB eBA by_ u (v₁ + 1 + v₂ + 1 + r) hk *
          ad.wallHalfChain g hxy hyx Âx Ây eAB eBA bx (u + 1 + v₁) (v₂ + 1 + r) hj) *ᵥ
            openMPV (A x) α β) := by
  obtain ⟨N, hN⟩ := ad.leftHalfOperator_triple_mulVec_openMPV hperm
    (leftAct_wallLeftEndpoint_left ad hÂ) (leftAct_wallLeftEndpoint_right ad hÂ)
    (leftAct_wallLeftEndpoint_left ad hÂ) hAB hBA
  refine ⟨N, fun u v₁ v₂ r L hi hj hk hv₁ hv₂ hr bz by_ bx α β ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN u v₁ v₂ r L hi hj hk hv₁ hv₂ hr bz by_ bx α β
  refine ⟨h1, ?_⟩
  simp only [wallHalfChain]
  rw [h1, h2, smul_smul]

/-- **Double exchange of three `g`-domain-wall half-chain operators**: by the same argument as
`wallHalfChain_triple_exchange_left`, generalized to a group element `g` of unrestricted order
(recovering the order-`2` relation `B^g_{x,gx} B^g_{gx,x} = c_{AB} c_{BA}` of arXiv:2405.00439,
Section IV.B--IV.C, `Papers/2405.00439/MPU-DW.tex` lines 2000--2016 and 2117), for sites
`k < j < i` separated from each other and from the right cut by a fixed buffer,
`O^{[k]}_{g,c} O^{[j]}_{g,b} O^{[i]}_{g,a} |ψ_{A_x}⟩_{α,β}`
`= B^g_{x,gx} O^{[k]}_{g,c} O^{[i]}_{g,b} O^{[j]}_{g,a} |ψ_{A_x}⟩_{α,β}`
`= (B^g_{x,gx} B^g_{gx,g²x}) O^{[i]}_{g,c} O^{[k]}_{g,b} O^{[j]}_{g,a} |ψ_{A_x}⟩_{α,β}`. -/
theorem groupWallHalfChain_triple_exchange [Fintype X]
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {g : G}
    {Â : (x : X) → Fin d → Matrix (Fin (D x)) (Fin (D x)) ℂ}
    {e : (y z : X) → Fin d → Matrix (Fin (D y)) (Fin (D z)) ℂ} {B : G → X → X → ℂ}
    (hÂ : IsSeparatingLeftInverseFamily Â A) (hB : ad.IsDomainWallFamily e B) (x : X) :
    ∃ N : ℕ, ∀ (u v₁ v₂ r L : ℕ)
      (hi : (u + 1 + v₁ + 1 + v₂) + 1 + r = L)
      (hj : (u + 1 + v₁) + 1 + (v₂ + 1 + r) = L)
      (hk : u + 1 + (v₁ + 1 + v₂ + 1 + r) = L),
      N ≤ v₁ → N ≤ v₂ → N ≤ r →
      ∀ (bc bb ba : Fin (F.bondDim g)) (α β : Fin (D x)),
      (ad.groupWallHalfChain g Â e bc u (v₁ + 1 + v₂ + 1 + r) hk *
          ad.groupWallHalfChain g Â e bb (u + 1 + v₁) (v₂ + 1 + r) hj *
          ad.groupWallHalfChain g Â e ba (u + 1 + v₁ + 1 + v₂) r hi) *ᵥ
          openMPV (A x) α β =
        B g x (g • x) • ((ad.groupWallHalfChain g Â e bc u (v₁ + 1 + v₂ + 1 + r) hk *
          ad.groupWallHalfChain g Â e bb (u + 1 + v₁ + 1 + v₂) r hi *
          ad.groupWallHalfChain g Â e ba (u + 1 + v₁) (v₂ + 1 + r) hj) *ᵥ
            openMPV (A x) α β) ∧
      (ad.groupWallHalfChain g Â e bc u (v₁ + 1 + v₂ + 1 + r) hk *
          ad.groupWallHalfChain g Â e bb (u + 1 + v₁) (v₂ + 1 + r) hj *
          ad.groupWallHalfChain g Â e ba (u + 1 + v₁ + 1 + v₂) r hi) *ᵥ
          openMPV (A x) α β =
        (B g x (g • x) * B g (g • x) (g • g • x)) •
          ((ad.groupWallHalfChain g Â e bc (u + 1 + v₁ + 1 + v₂) r hi *
            ad.groupWallHalfChain g Â e bb u (v₁ + 1 + v₂ + 1 + r) hk *
            ad.groupWallHalfChain g Â e ba (u + 1 + v₁) (v₂ + 1 + r) hj) *ᵥ
              openMPV (A x) α β) := by
  obtain ⟨N, hN⟩ := ad.leftHalfOperator_triple_mulVec_openMPV hperm
    (fun s ↦ by simpa using leftAct_groupWallLeftEndpoint ad hÂ x s)
    (fun s ↦ by simpa using leftAct_groupWallLeftEndpoint ad hÂ (g • x) s)
    (fun s ↦ by simpa using leftAct_groupWallLeftEndpoint ad hÂ (g • g • x) s)
    (hB g x (g • x)) (hB g (g • x) (g • g • x))
  refine ⟨N, fun u v₁ v₂ r L hi hj hk hv₁ hv₂ hr bc bb ba α β ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN u v₁ v₂ r L hi hj hk hv₁ hv₂ hr bc bb ba α β
  refine ⟨h1, ?_⟩
  simp only [groupWallHalfChain]
  rw [h1, h2, smul_smul]

end BlockActionData

end GroupFamily

end MPOTensor
