/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorGroup.DomainWallHalfChain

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
`c_{AB}` and then `c_{BA}` by the local action with an open right end
(`MPOTensor.GroupFamily.BlockActionData.IsDomainWallAction.exists_mul_evalWord_eq`), while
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

variable {d : ℕ}

namespace GroupFamily

variable {G X : Type*} [Group G] {F : GroupFamily G (Fin d)} [MulAction G X] {D : X → ℕ}
  {A : (x : X) → MPSTensor d (D x)}

namespace BlockActionData

variable (ad : BlockActionData F A)

section Exchange

variable
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {g : G} {x y z : X}
    {hxy : g • x = y} {hyz : g • y = z}
    {E : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ}
    {e₁ : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ}
    {e₂ : Fin d → Matrix (Fin (D y)) (Fin (D z)) ℂ}
    (hEx : ∀ a, leftAct E (A x) a = e₁ a * (castIndex D hxy * ad.V g x))
    (hEy : ∀ a, leftAct E (A y) a = e₂ a * (castIndex D hyz * ad.V g y))

variable {w : X} {hzw : g • z = w} {e₃ : Fin d → Matrix (Fin (D z)) (Fin (D w)) ℂ} {c₁ c₂ : ℂ}
    (hEz : ∀ a, leftAct E (A z) a = e₃ a * (castIndex D hzw * ad.V g z))
    (he₁ : ad.IsDomainWallAction g hxy hyz e₁ e₂ c₁)
    (he₂ : ad.IsDomainWallAction g hyz hzw e₂ e₃ c₂)

include hperm hEx hEy hEz he₁ he₂

/-- **Triple-operator comparison against sequential creation** for sites `k < j < i`:
`O^{[k]}_{b₃} O^{[i]}_{b₂} O^{[j]}_{b₁} |ψ_{A_x}⟩_{α,β}` equals
`(c₁ * c₂) • O^{[i]}_{b₃} O^{[j]}_{b₂} O^{[k]}_{b₁} |ψ_{A_x}⟩_{α,β}`. -/
private theorem leftHalfOperator_triple_crossing_eq :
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
  obtain ⟨N₁, H₁⟩ := he₁.exists_mul_evalWord_eq ad hperm
  obtain ⟨N₂, H₂⟩ := he₂.exists_mul_evalWord_eq ad hperm
  -- the right factor after two operators absorbs `A z`
  have hR := (ad.absorbs_wallTail hperm hxy).actTail ad hperm hyz
  set M := F.bondDim g * D y + F.bondDim g * D x
  refine ⟨N₁ + N₂ + M, fun u v₁ v₂ r L hi hj hk hv₁ hv₂ hr b₃ b₂ b₁ α β ↦ funext fun τ ↦ ?_⟩
  obtain ⟨r₁, rfl⟩ : ∃ r₁, r = r₁ + M := ⟨r - M, by omega⟩
  -- every configuration is split at the three sites `k < j < i`
  have hsplit : ∀ (p : Fin u → Fin d) a (μ₁ : Fin v₁ → Fin d) b (μ₂ : Fin v₂ → Fin d) c ν,
      halfConfig hk (p, a, halfSplit (v₁ + 1 + v₂) (r₁ + M) (halfSplit v₁ v₂ (μ₁, b, μ₂), c, ν)) =
        halfConfig hi (halfSplit (u + 1 + v₁) v₂ (halfSplit u v₁ (p, a, μ₁), b, μ₂), c, ν) := by
    intro p a μ₁ b μ₂ c ν
    refine halfConfig_eq_halfConfig hk hi _ _ ?_
    simp only [halfSplit, Equiv.coe_fn_mk, List.ofFn_fin_append]
    simp [List.append_assoc]
  obtain ⟨⟨p, a, ρ⟩, rfl⟩ := (halfConfig hk).surjective τ
  obtain ⟨⟨ρ, c, ν⟩, rfl⟩ := (halfSplit (v₁ + 1 + v₂) (r₁ + M)).surjective ρ
  obtain ⟨⟨μ₁, b, μ₂⟩, rfl⟩ := (halfSplit v₁ v₂).surjective ρ
  obtain ⟨ν₁, ν₂, rfl⟩ : ∃ ν₁ ν₂, ν = Fin.append ν₁ ν₂ :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := ν)).symm⟩
  rw [Pi.smul_apply]
  conv_lhs => rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  conv_rhs => rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  -- left-hand side: the last operator passes over both walls
  have hL : ∀ p a ρ,
      ((leftHalfOperator (F.tensor g) E b₂ (u + 1 + v₁ + 1 + v₂) (r₁ + M) hi *
          leftHalfOperator (F.tensor g) E b₁ (u + 1 + v₁) (v₂ + 1 + (r₁ + M)) hj) *ᵥ
          openMPV (A x) α β) (halfConfig hk (p, a, ρ)) =
        (Kraus.evalWord (A x) (List.ofFn p) * A x a *
          (wallChain (A x) e₁ (A y) ((halfSplit (v₁ + 1 + v₂) (r₁ + M)).symm ρ).1 *
            e₂ ((halfSplit (v₁ + 1 + v₂) (r₁ + M)).symm ρ).2.1 *
            ad.actTail hyz (ad.wallTail hxy) (r₁ + M)
              ((halfSplit (v₁ + 1 + v₂) (r₁ + M)).symm ρ).2.2))
          α (finProdFinEquiv (b₂, finProdFinEquiv (b₁, β))) := by
    intro p a ρ
    obtain ⟨⟨ρ, c, ν⟩, rfl⟩ := (halfSplit (v₁ + 1 + v₂) (r₁ + M)).surjective ρ
    obtain ⟨⟨μ₁, b, μ₂⟩, rfl⟩ := (halfSplit v₁ v₂).surjective ρ
    have h₁ : halfSplit (u + 1 + v₁) v₂ (halfSplit u v₁ (p, a, μ₁), b, μ₂) =
      Fin.append (Fin.append (Fin.append (Fin.append p ![a]) μ₁) ![b]) μ₂ := rfl
    have h₂ : halfSplit v₁ v₂ (μ₁, b, μ₂) = Fin.append (Fin.append μ₁ ![b]) μ₂ := rfl
    rw [hsplit, ad.leftHalfOperator_mul_mulVec_openMPV hperm hEx hEy hi hj (by omega),
      Equiv.symm_apply_apply, h₁, h₂, wallChain_append, wallChain_append, List.ofFn_fin_append,
      List.ofFn_fin_append]
    simp [Kraus.evalWord_append, Matrix.mul_assoc]
  -- right-hand side: no operator passes over a wall
  have hj' : u + 1 + (v₁ + 1 + (v₂ + 1 + (r₁ + M))) = L := by omega
  have hR' := ad.leftHalfOperator_mulVec_actTail hEz hi _ _
    (hR.apply_halfConfig hi hj (by omega)
      (ad.leftHalfOperator_mul_mulVec_openMPV hperm hEx hEy hj hj' (by omega) b₂ b₁ α β)) b₃
    (halfSplit (u + 1 + v₁) v₂ (halfSplit u v₁ (p, a, μ₁), b, μ₂)) c (Fin.append ν₁ ν₂)
  rw [leftHalfOperator_mulVec_entry _ _ _ hk (fun p ↦ Kraus.evalWord (A x) (List.ofFn p)) (A x)
      (fun ρ ↦ wallChain (A x) e₁ (A y) ((halfSplit (v₁ + 1 + v₂) (r₁ + M)).symm ρ).1 *
        e₂ ((halfSplit (v₁ + 1 + v₂) (r₁ + M)).symm ρ).2.1 *
        ad.actTail hyz (ad.wallTail hxy) (r₁ + M) ((halfSplit (v₁ + 1 + v₂) (r₁ + M)).symm ρ).2.2)
      α _ _ hL, hEx, physAct_halfSplit _ (wallChain (A x) e₁ (A y)) e₂
      (ad.actTail hyz (ad.wallTail hxy) (r₁ + M)), hR.physAct _ _ _ le_rfl, hsplit,
    leftHalfOperator_congr_right b₁ (by omega) hk hj', hR', actTail, hR.physAct _ _ _ le_rfl,
    Equiv.symm_apply_apply]
  have h₁ : halfSplit u v₁ (p, a, μ₁) = Fin.append (Fin.append p ![a]) μ₁ := rfl
  have h₂ : halfSplit v₁ v₂ (μ₁, b, μ₂) = Fin.append (Fin.append μ₁ ![b]) μ₂ := rfl
  rw [h₁, h₂, wallChain_append, physAct_wallChain]
  have key₁ := H₁ (List.ofFn μ₁) (List.ofFn μ₂) b (by simp; omega) (by simp; omega)
  have key₂ := H₂ (List.ofFn μ₂) (List.ofFn ν₁) c (by simp; omega) (by simp; omega)
  have key : castIndex D hxy * ad.V g x * (Kraus.evalWord (actTensor (F.tensor g) (A x))
        (List.ofFn μ₁) * actRect (F.tensor g) e₁ b *
          Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn μ₂)) *
        actRect (F.tensor g) e₂ c * Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn ν₁) =
      (c₁ * c₂) • (Kraus.evalWord (A y) (List.ofFn μ₁) * e₂ b * (Kraus.evalWord (A z)
        (List.ofFn μ₂) * e₃ c * (castIndex D hzw * ad.V g z) *
          Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn ν₁))) := by
    rw [mul_smul, ← Matrix.mul_smul, ← key₂]
    simp only [← Matrix.mul_assoc] at key₁ ⊢
    rw [key₁]
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply] using
    congrArg (fun Z ↦ (Kraus.evalWord (A x) (List.ofFn p) * e₁ a * Z *
      physAct (F.tensor g) (ad.actTail hyz (ad.wallTail hxy) M) ν₂) α
        (finProdFinEquiv (b₃, finProdFinEquiv (b₂, finProdFinEquiv (b₁, β))))) key

/-- **Generic triple-operator exchange (`DWstat`)** (arXiv:2405.00439, `DWstat`,
`Papers/2405.00439/MPU-DW.tex` lines 1659--1663): for sites `k < j < i` separated from each
other and from the right cut by a fixed buffer, the two successive exchanges hold:
`O^{[k]}_{b₃} O^{[j]}_{b₂} O^{[i]}_{b₁} |ψ_{A_x}⟩_{α,β}`
`= c₁ • O^{[k]}_{b₃} O^{[i]}_{b₂} O^{[j]}_{b₁} |ψ_{A_x}⟩_{α,β}` and
`O^{[k]}_{b₃} O^{[i]}_{b₂} O^{[j]}_{b₁} |ψ_{A_x}⟩_{α,β}`
`= c₂ • O^{[i]}_{b₃} O^{[k]}_{b₂} O^{[j]}_{b₁} |ψ_{A_x}⟩_{α,β}`
(which combine to the double-exchange factor `c₁ * c₂`). -/
theorem leftHalfOperator_triple_mulVec_openMPV :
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

end Exchange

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
