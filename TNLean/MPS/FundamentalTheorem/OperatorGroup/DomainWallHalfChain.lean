/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorGroup.DomainWallStringGroup
import QICLean.ManyBody.Hamiltonian.KroneckerSum
import TNLean.MPS.Tensor.Reduction.ReductionResidual
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# Open-leg half-chain domain-wall operators and their exchange relation

Garre-Rubio and Schuch (arXiv:2405.00439, Section III.F, `Papers/2405.00439/MPU-DW.tex` lines
1427--1659, and Section IV.B, lines 1984--2006) isolate a single domain wall by cutting the
domain-wall string operator `O^{[i,j]}` of `eq:DWophys` in the middle, leaving an open virtual
bond `x` of the matrix product operator at the right cut: the half-chain operator `O^{[i]}_x`
acts by the identity before site `i`, by the left endpoint tensor at site `i`, and by the
operator tensor `U` from site `i + 1` to the cut with the right virtual leg fixed to `x`.

Acting on the open-boundary matrix product state `|ψ_A⟩_{α,β}` (`MPOTensor.openMPV`), the left
endpoint tensor turns site `i` into `e_{AB} V_B`, and buffered right-absorption of the action
tensors (`MPOTensor.GroupFamily.BlockActionData.V_mul_evalWord_append_of_right_buffer`, the
buffered form of `eq:Wdef`, lines 581--639, derived from the residual nilpotency bound of
`ReductionResidual.lean`) pulls `B` tensors out to the left of `V_B`, leaving a fixed-width
boundary tail at the right cut. In general a half-chain operator replaces the right factor `R` of
a state by `V_{g,x} (O_g · R)`, and this right factor again lets words of the next block out on
its left (`MPOTensor.GroupFamily.BlockActionData.Absorbs`). Together with the local action with
an open right end (`IsDomainWallAction.exists_mul_evalWord_eq`), this proves the open-leg
exchange relation for `j < i` (`eq:z2int`, lines 1493--1656):

`O^{[j]}_x O^{[i]}_y |ψ_A⟩_{α,β} = c_{AB} O^{[i]}_x O^{[j]}_y |ψ_A⟩_{α,β}`,

for all open operator legs `x`, `y` and all open state boundaries `α`, `β`, without gluing
right endpoints. The same construction proves the finite-group open-leg exchange
`O^{[j]}_{g,a} O^{[i]}_{g,b} |ψ_{A_x}⟩_{α,β} = B^g_{x,gx} O^{[i]}_{g,a} O^{[j]}_{g,b}
|ψ_{A_x}⟩_{α,β}` of Section IV.B (lines 1984--2006). Contracting the open legs against
arbitrary right-half operator families (`MPOTensor.glueHalfOperators_exchange`) recovers the
glued periodic string exchange (`eq:DWophys`, `eq:DWophysG`, line 1489). The triple-exchange
statistics relation (`DWstat`, lines 1659--1663) is proved in
`TNLean/MPS/FundamentalTheorem/OperatorGroup/DomainWallHalfChainStatistics.lean`.

**Local fix (nondegenerate domain walls, blocked local action):** the local action
`IsDomainWallAction` has nonzero walls and phases and holds against regions longer than a
buffer, and right-buffer absorption holds against a buffer of width given by the residual
nilpotency bound rather than one fixed-point site; documented in
`docs/paper-gaps/gs24_domain_wall_nondegenerate.tex`. Together with
`DomainWallHalfChainStatistics.lean`, this resolves the half-chain gluing scope restriction of
`docs/paper-gaps/gs24_domain_wall_half_string_gluing.tex`.

## Main definitions

* `MPOTensor.openMPV`: open-boundary matrix product state `σ ↦ (B^σ)_{α,β}`.
* `MPOTensor.leftHalfOperator`, `MPOTensor.rightHalfOperator`: left and right half-chain
  operators with an open operator bond `x` at the cut.
* `MPOTensor.glueHalfOperators`: contraction `∑_x O_L(x) ⊗ O_R(x)` of left and right
  half-chain operator families across a cut.
* `MPOTensor.GroupFamily.BlockActionData.wallHalfChain`,
  `MPOTensor.GroupFamily.BlockActionData.groupWallHalfChain`: the half-chain domain-wall
  operators `O^{[i]}_x` and `O^{[i]}_{g,a}`.

## Main results

* `MPOTensor.GroupFamily.BlockActionData.V_mul_evalWord_append_of_right_buffer`: buffered
  right-absorption `V_{g,x} (O_g · A_x)^{c q} = A_y^c V_{g,x} (O_g · A_x)^q` (`eq:Wdef`).
* `MPOTensor.GroupFamily.BlockActionData.leftHalfOperator_mulVec_actTail`: a half-chain operator
  creates a domain wall and replaces the right factor `R` by `V_{g,x} (O_g · R)`.
* `MPOTensor.glueHalfOperators_leftHalfOperator_rightHalfOperator`,
  `MPOTensor.glueHalfOperators_exchange`: gluing left and right half-chain operators recovers
  `MPOTensor.stringOperator` and transports open-leg exchanges to arbitrary right halves.
* `MPOTensor.GroupFamily.BlockActionData.wallHalfChain_mul_wallHalfChain_mulVec_openMPV_left`,
  `MPOTensor.GroupFamily.BlockActionData.wallHalfChain_mul_wallHalfChain_mulVec_openMPV_right`:
  the open-leg half-chain exchange `eq:z2int` on `|ψ_A⟩` and `|ψ_B⟩`.
* `MPOTensor.GroupFamily.BlockActionData.groupWallHalfChain_mul_groupWallHalfChain_mulVec_openMPV`:
  the finite-group open-leg exchange of Section IV.B.
* `MPOTensor.GroupFamily.BlockActionData.wallString_swap_left_of_halfChain`,
  `MPOTensor.GroupFamily.BlockActionData.groupWallString_swap_left_of_halfChain`:
  gluing recovery of periodic string exchange for arbitrary right endpoints beyond the cut.

## References
- [arXiv:2405.00439](https://arxiv.org/abs/2405.00439) -- Garre-Rubio, Schuch,
  *Fractional domain wall statistics in spin chains with anomalous symmetries*
- [arXiv:1706.07329](https://arxiv.org/abs/1706.07329) -- Molnár, Ge, Schuch, Cirac,
  *A generalization of the injectivity condition for projected entangled pair states*
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

variable {d D₁ : ℕ}

/-! ### Open-boundary states and half-chain operators -/

/-- **Open-boundary matrix product state vector** `|ψ_B⟩_{α,β}`: on a chain of length `L`, the
component at configuration `σ` is the `(α, β)` matrix entry `(B^σ)_{α,β}`.

Source: arXiv:2405.00439, `Papers/2405.00439/MPU-DW.tex` lines 1451--1489 (the half-chain
MPS with open left and right virtual boundaries). -/
noncomputable def openMPV {D L : ℕ} (B : MPSTensor d D) (α β : Fin D) (σ : Fin L → Fin d) : ℂ :=
  Kraus.evalWord B (List.ofFn σ) α β

/-- The configurations of a chain of `k + 1 + r` sites, split at site `k` into a left region,
site `k`, and a right region. -/
def halfSplit (k r : ℕ) :
    (Fin k → Fin d) × Fin d × (Fin r → Fin d) ≃ (Fin (k + 1 + r) → Fin d) where
  toFun s := Fin.append (Fin.append s.1 ![s.2.1]) s.2.2
  invFun τ :=
    (fun j : Fin k ↦ τ (Fin.castAdd r (Fin.castAdd 1 j)),
      τ (Fin.castAdd r (Fin.natAdd k 0)),
      fun j : Fin r ↦ τ (Fin.natAdd (k + 1) j))
  left_inv s := by
    obtain ⟨p, a, μ⟩ := s
    simp
  right_inv τ := (eq_append_append τ).symm

/-- The configurations of a chain of `L = k + 1 + r` sites, split at site `k`. -/
def halfConfig {k r L : ℕ} (h : k + 1 + r = L) :
    (Fin k → Fin d) × Fin d × (Fin r → Fin d) ≃ (Fin L → Fin d) :=
  (halfSplit k r).trans (Equiv.arrowCongr (finCongr h) (Equiv.refl _))

/-- The word of a configuration split at one site. -/
theorem ofFn_halfConfig {k r L : ℕ} (h : k + 1 + r = L)
    (s : (Fin k → Fin d) × Fin d × (Fin r → Fin d)) :
    List.ofFn (halfConfig h s) = List.ofFn s.1 ++ s.2.1 :: List.ofFn s.2.2 := by
  have : halfConfig h s = halfSplit k r s ∘ Fin.cast h.symm := by
    funext t
    simp [halfConfig, Equiv.arrowCongr_apply]
  rw [this, Function.comp_def, ← List.ofFn_congr h]
  simp only [halfSplit, Equiv.coe_fn_mk, List.ofFn_fin_append]
  simp

/-- Two one-site splits of a chain of `L` sites give the same configuration when their words
agree. -/
theorem halfConfig_eq_halfConfig {k r k' r' L : ℕ} (h : k + 1 + r = L) (h' : k' + 1 + r' = L)
    (s : (Fin k → Fin d) × Fin d × (Fin r → Fin d))
    (s' : (Fin k' → Fin d) × Fin d × (Fin r' → Fin d))
    (hs : List.ofFn s.1 ++ s.2.1 :: List.ofFn s.2.2 =
      List.ofFn s'.1 ++ s'.2.1 :: List.ofFn s'.2.2) :
    halfConfig h s = halfConfig h' s' := by
  apply List.ofFn_injective
  rw [ofFn_halfConfig, ofFn_halfConfig, hs]

/-- A chain with two marked sites can be split at either of them. -/
theorem halfConfig_halfSplit {u v r L : ℕ} (h₁ : (u + 1 + v) + 1 + r = L)
    (h₂ : u + 1 + (v + 1 + r) = L) (p : Fin u → Fin d) (a : Fin d) (μ : Fin v → Fin d)
    (b : Fin d) (ν : Fin r → Fin d) :
    halfConfig h₂ (p, a, halfSplit v r (μ, b, ν)) =
      halfConfig h₁ (halfSplit u v (p, a, μ), b, ν) := by
  refine halfConfig_eq_halfConfig h₂ h₁ _ _ ?_
  simp only [halfSplit, Equiv.coe_fn_mk, List.ofFn_fin_append]
  simp [List.append_assoc]

/-- The open-boundary state on a configuration split at one site. -/
theorem openMPV_halfConfig {D k r L : ℕ} (B : MPSTensor d D) (α β : Fin D) (h : k + 1 + r = L)
    (p : Fin k → Fin d) (a : Fin d) (μ : Fin r → Fin d) :
    openMPV B α β (halfConfig h (p, a, μ)) =
      (Kraus.evalWord B (List.ofFn p) * B a * Kraus.evalWord B (List.ofFn μ)) α β := by
  rw [openMPV, ofFn_halfConfig]
  simp [Kraus.evalWord_append, Kraus.evalWord_cons, Matrix.mul_assoc]

/-- The kernel of a left half-chain operator on split configurations: the identity on the `k`
sites before the endpoint times the matrix entry `(E^{a a'} T^{μ μ'})_{0, x}` with open right
virtual bond `x`. -/
noncomputable def leftHalfKernel (T : MPOTensor d D₁)
    (E : Fin d → Fin d → Matrix (Fin 1) (Fin D₁) ℂ) (x : Fin D₁) (k r : ℕ) :
    Matrix ((Fin k → Fin d) × Fin d × (Fin r → Fin d))
      ((Fin k → Fin d) × Fin d × (Fin r → Fin d)) ℂ :=
  Matrix.of fun s s' ↦ (if s.1 = s'.1 then 1 else 0) *
    (E s.2.1 s'.2.1 * evalWord T (List.ofFn s.2.2) (List.ofFn s'.2.2)) 0 x

/-- **The left half-chain operator** `O^{[i]}_x` with left endpoint tensor `E` at site `k`,
bulk operator tensor `T` on the `r` sites to its right, and open operator virtual leg `x` at
the right cut, on a half-chain of `L = k + 1 + r` sites.

Source: arXiv:2405.00439, `Papers/2405.00439/MPU-DW.tex` lines 1431--1450 (`O^{[i]}_x`) and
lines 1984--1998 (`O^{[i]}_{g,a}`). -/
noncomputable def leftHalfOperator (T : MPOTensor d D₁)
    (E : Fin d → Fin d → Matrix (Fin 1) (Fin D₁) ℂ) (x : Fin D₁) {L : ℕ} (k r : ℕ)
    (h : k + 1 + r = L) : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ :=
  (leftHalfKernel T E x k r).submatrix (halfConfig h).symm (halfConfig h).symm

/-- Reindexing `leftHalfOperator` along an equality of the right-region length. -/
theorem leftHalfOperator_congr_right {T : MPOTensor d D₁}
    {E : Fin d → Fin d → Matrix (Fin 1) (Fin D₁) ℂ} (x : Fin D₁) {k r r' L : ℕ}
    (hr : r = r') (h : k + 1 + r = L) (h' : k + 1 + r' = L) :
    leftHalfOperator T E x k r h = leftHalfOperator T E x k r' h' := by
  subst hr
  rfl

/-- The kernel of a right half-chain operator on split configurations: the matrix entry
`(T^{μ μ'} F^{b b'})_{x, 0}` with open left virtual bond `x` times the identity on the `n`
sites after the right endpoint. -/
noncomputable def rightHalfKernel (T : MPOTensor d D₁)
    (F : Fin d → Fin d → Matrix (Fin D₁) (Fin 1) ℂ) (x : Fin D₁) (m n : ℕ) :
    Matrix ((Fin m → Fin d) × Fin d × (Fin n → Fin d))
      ((Fin m → Fin d) × Fin d × (Fin n → Fin d)) ℂ :=
  Matrix.of fun s s' ↦ (if s.2.2 = s'.2.2 then 1 else 0) *
    (evalWord T (List.ofFn s.1) (List.ofFn s'.1) * F s.2.1 s'.2.1) x 0

/-- **The right half-chain operator** complementary to `MPOTensor.leftHalfOperator`: bulk
operator tensor `T` on the `m` sites from the cut (with open left virtual bond `x`), right
endpoint tensor `F` at site `m`, and the identity on the `n` sites after it.

Source: arXiv:2405.00439, `Papers/2405.00439/MPU-DW.tex` line 1489 (the right half of a
domain-wall string re-glued to `O^{[i]}_x`). -/
noncomputable def rightHalfOperator (T : MPOTensor d D₁)
    (F : Fin d → Fin d → Matrix (Fin D₁) (Fin 1) ℂ) (x : Fin D₁) {R : ℕ} (m n : ℕ)
    (h : m + 1 + n = R) : Matrix (Fin R → Fin d) (Fin R → Fin d) ℂ :=
  (rightHalfKernel T F x m n).submatrix (halfConfig h).symm (halfConfig h).symm

/-- A left endpoint followed by the physical action of the bulk tensor expands into the sum over
input configurations of the open-leg half-chain coefficients. -/
private theorem leftAct_mul_physAct_apply {r m₁ m₂ m₃ : ℕ}
    (E : Fin d → Fin d → Matrix (Fin 1) (Fin D₁) ℂ) (T : MPOTensor d D₁)
    (C : Fin d → Matrix (Fin m₁) (Fin m₂) ℂ) (P : (Fin r → Fin d) → Matrix (Fin m₂) (Fin m₃) ℂ)
    (a : Fin d) (μ : Fin r → Fin d) (γ : Fin m₁) (x : Fin D₁) (β : Fin m₃) :
    (leftAct E C a * physAct T P μ) γ (finProdFinEquiv (x, β)) =
      ∑ a', ∑ μ', (E a a' * evalWord T (List.ofFn μ) (List.ofFn μ')) 0 x *
        (C a' * P μ') γ β := by
  rw [leftAct, physAct, Matrix.submatrix_mul_equiv]
  simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, Matrix.submatrix_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply]
  exact Finset.sum_comm

/-- The left half-chain operator sums over the configurations at and to the right of the
endpoint. -/
theorem leftHalfOperator_mulVec_halfConfig (T : MPOTensor d D₁)
    (E : Fin d → Fin d → Matrix (Fin 1) (Fin D₁) ℂ) (x : Fin D₁) {k r L : ℕ} (h : k + 1 + r = L)
    (ψ : (Fin L → Fin d) → ℂ) (p : Fin k → Fin d) (a : Fin d) (μ : Fin r → Fin d) :
    (leftHalfOperator T E x k r h *ᵥ ψ) (halfConfig h (p, a, μ)) =
      ∑ a', ∑ μ', (E a a' * evalWord T (List.ofFn μ) (List.ofFn μ')) 0 x *
        ψ (halfConfig h (p, a', μ')) := by
  rw [leftHalfOperator, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_apply,
    Equiv.symm_apply_apply]
  simp only [Matrix.mulVec, dotProduct, leftHalfKernel, Matrix.of_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, Function.comp_apply]
  rw [Fintype.sum_eq_single p (fun y hy ↦ by simp [Ne.symm hy])]
  simp

/-- **Action of a left half-chain operator on a factored open-boundary state.** If `ψ` is the
`(α, β)` entry of `X p * C a * P μ`, then `O^{[k]}_x ψ` is the `(α, (x, β))` entry of
`X p * leftAct E C a * physAct T P μ`. -/
theorem leftHalfOperator_mulVec_entry {m₀ m₁ m₂ m₃ k r L : ℕ} (T : MPOTensor d D₁)
    (E : Fin d → Fin d → Matrix (Fin 1) (Fin D₁) ℂ) (x : Fin D₁) (h : k + 1 + r = L)
    (X : (Fin k → Fin d) → Matrix (Fin m₀) (Fin m₁) ℂ)
    (C : Fin d → Matrix (Fin m₁) (Fin m₂) ℂ)
    (P : (Fin r → Fin d) → Matrix (Fin m₂) (Fin m₃) ℂ)
    (α : Fin m₀) (β : Fin m₃) (ψ : (Fin L → Fin d) → ℂ)
    (hψ : ∀ p a μ, ψ (halfConfig h (p, a, μ)) = (X p * C a * P μ) α β)
    (p : Fin k → Fin d) (a : Fin d) (μ : Fin r → Fin d) :
    (leftHalfOperator T E x k r h *ᵥ ψ) (halfConfig h (p, a, μ)) =
      (X p * leftAct E C a * physAct T P μ) α (finProdFinEquiv (x, β)) := by
  have hM : ∀ a' μ', (X p * C a' * P μ') α β = ∑ γ, X p α γ * (C a' * P μ') γ β := fun _ _ ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
  rw [leftHalfOperator_mulVec_halfConfig, Matrix.mul_assoc (X p), Matrix.mul_apply]
  simp_rw [hψ, hM, leftAct_mul_physAct_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext a'; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun μ' _ ↦
    Finset.sum_congr rfl fun γ _ ↦ by ring

/-- The physical action on a product split at one site acts factor by factor. -/
theorem physAct_halfSplit {m₀ m₁ m₂ m₃ k r : ℕ} (T : MPOTensor d D₁)
    (X : (Fin k → Fin d) → Matrix (Fin m₀) (Fin m₁) ℂ) (C : Fin d → Matrix (Fin m₁) (Fin m₂) ℂ)
    (Y : (Fin r → Fin d) → Matrix (Fin m₂) (Fin m₃) ℂ)
    (p : Fin k → Fin d) (a : Fin d) (μ : Fin r → Fin d) :
    physAct T (fun ρ ↦ X ((halfSplit k r).symm ρ).1 * C ((halfSplit k r).symm ρ).2.1 *
        Y ((halfSplit k r).symm ρ).2.2) (halfSplit k r (p, a, μ)) =
      physAct T X p * actRect T C a * physAct T Y μ := by
  have h := physAct_append T
    (fun ρ : Fin (k + 1) → Fin d ↦ X (fun j ↦ ρ (Fin.castAdd 1 j)) * C (ρ (Fin.natAdd k 0))) Y
    (Fin.append p ![a]) μ
  have h' := physAct_append T X (fun ρ : Fin 1 → Fin d ↦ C (ρ 0)) p ![a]
  rw [physAct_single] at h'
  rw [h'] at h
  exact h

/-! ### Gluing left and right half-chain operators across a cut -/

/-- Splitting a chain of `Ltot = L + R` sites at the cut between site `L - 1` and site `L`. -/
def cutConfig {L R Ltot : ℕ} (hLR : L + R = Ltot) :
    (Fin L → Fin d) × (Fin R → Fin d) ≃ (Fin Ltot → Fin d) :=
  (Fin.appendEquiv L R).trans (Equiv.arrowCongr (finCongr hLR) (Equiv.refl _))

/-- The word of a configuration split at a cut. -/
theorem ofFn_cutConfig {L R Ltot : ℕ} (hLR : L + R = Ltot) (σL : Fin L → Fin d)
    (σR : Fin R → Fin d) :
    List.ofFn (cutConfig hLR (σL, σR)) = List.ofFn σL ++ List.ofFn σR := by
  have : cutConfig hLR (σL, σR) = Fin.append σL σR ∘ Fin.cast hLR.symm := by
    funext t
    simp [cutConfig, Equiv.arrowCongr_apply, Fin.appendEquiv]
  rw [this, Function.comp_def, ← List.ofFn_congr hLR, List.ofFn_fin_append]

/-- **Gluing left and right half-chain operator families** along a cut `L + R = Ltot`:
`∑_x O_L(x) ⊗ O_R(x)`, contracting the open virtual bond `x : Fin D₁` at the cut.

Source: arXiv:2405.00439, `Papers/2405.00439/MPU-DW.tex` line 1489 (re-gluing the open-leg
half-chain operator with the complementary half of a string). -/
noncomputable def glueHalfOperators {L R Ltot : ℕ} (hLR : L + R = Ltot)
    (O_L : Fin D₁ → Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ)
    (O_R : Fin D₁ → Matrix (Fin R → Fin d) (Fin R → Fin d) ℂ) :
    Matrix (Fin Ltot → Fin d) (Fin Ltot → Fin d) ℂ :=
  (∑ x : Fin D₁, O_L x ⊗ₖ O_R x).submatrix (cutConfig hLR).symm (cutConfig hLR).symm

/-- **Gluing a left and right half-chain operator recovers the full string operator**
(`eq:DWophys`, `Papers/2405.00439/MPU-DW.tex` line 1489): contracting the open bond `x` of
`leftHalfOperator T E x` and `rightHalfOperator T F x` across a cut between the two endpoints
yields `stringOperator T E F`. -/
theorem glueHalfOperators_leftHalfOperator_rightHalfOperator {k lL lR n L R Ltot : ℕ}
    (T : MPOTensor d D₁) (E : Fin d → Fin d → Matrix (Fin 1) (Fin D₁) ℂ)
    (F : Fin d → Fin d → Matrix (Fin D₁) (Fin 1) ℂ)
    (hL : k + 1 + lL = L) (hR : lR + 1 + n = R) (hLR : L + R = Ltot)
    (htot : k + 1 + (lL + lR) + 1 + n = Ltot) :
    glueHalfOperators hLR (fun x ↦ leftHalfOperator T E x k lL hL)
        (fun x ↦ rightHalfOperator T F x lR n hR) =
      stringOperator T E F k (lL + lR) n htot := by
  ext σ σ'
  obtain ⟨⟨σL, σR⟩, rfl⟩ := (cutConfig hLR).surjective σ
  obtain ⟨⟨σL', σR'⟩, rfl⟩ := (cutConfig hLR).surjective σ'
  obtain ⟨⟨p, a, μL⟩, rfl⟩ := (halfConfig hL).surjective σL
  obtain ⟨⟨μR, b, q⟩, rfl⟩ := (halfConfig hR).surjective σR
  obtain ⟨⟨p', a', μL'⟩, rfl⟩ := (halfConfig hL).surjective σL'
  obtain ⟨⟨μR', b', q'⟩, rfl⟩ := (halfConfig hR).surjective σR'
  have hcfg : ∀ (p₀ : Fin k → Fin d) (a₀ : Fin d) (μL₀ : Fin lL → Fin d) (μR₀ : Fin lR → Fin d)
      (b₀ : Fin d) (q₀ : Fin n → Fin d),
      cutConfig hLR (halfConfig hL (p₀, a₀, μL₀), halfConfig hR (μR₀, b₀, q₀)) =
        wallConfig htot (p₀, a₀, Fin.append μL₀ μR₀, b₀, q₀) := fun p₀ a₀ μL₀ μR₀ b₀ q₀ ↦ by
    apply List.ofFn_injective
    rw [ofFn_cutConfig, ofFn_halfConfig, ofFn_halfConfig, ofFn_wallConfig, List.ofFn_fin_append]
    simp [List.append_assoc]
  rw [glueHalfOperators, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    hcfg, hcfg, stringOperator, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, leftHalfOperator, rightHalfOperator,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, leftHalfKernel, rightHalfKernel,
    stringKernel, Matrix.of_apply]
  rw [List.ofFn_fin_append, List.ofFn_fin_append,
    evalWord_append T (List.ofFn μL) (List.ofFn μL') (List.ofFn μR) (List.ofFn μR') (by simp)]
  have hmul :
      (E a a' * (evalWord T (List.ofFn μL) (List.ofFn μL') *
          evalWord T (List.ofFn μR) (List.ofFn μR')) * F b b') 0 0 =
        ∑ x : Fin D₁, (E a a' * evalWord T (List.ofFn μL) (List.ofFn μL')) 0 x *
          (evalWord T (List.ofFn μR) (List.ofFn μR') * F b b') x 0 := by
    rw [show E a a' * (evalWord T (List.ofFn μL) (List.ofFn μL') *
          evalWord T (List.ofFn μR) (List.ofFn μR')) * F b b' =
        (E a a' * evalWord T (List.ofFn μL) (List.ofFn μL')) *
          (evalWord T (List.ofFn μR) (List.ofFn μR') * F b b') by simp only [Matrix.mul_assoc],
      Matrix.mul_apply]
  rw [hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- **Gluing transports open-leg half-chain exchanges to arbitrary right halves** (arXiv:2405.00439,
`Papers/2405.00439/MPU-DW.tex` line 1489): if two pairs of left half-chain operators satisfy an
open-leg exchange relation on `openMPV B α β` for all open legs `x`, `y` and all boundaries
`α`, `β`, then contracting them against any two right-half operator families `O_R₁`, `O_R₂`
yields the corresponding exchange relation on the periodic state `MPTensor.mpv B`. -/
theorem glueHalfOperators_exchange {D L R Ltot : ℕ} (B : MPSTensor d D) (hLR : L + R = Ltot)
    (O_L₁ O_L₂ O_L₁' O_L₂' : Fin D₁ → Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ)
    (O_R₁ O_R₂ : Fin D₁ → Matrix (Fin R → Fin d) (Fin R → Fin d) ℂ) {c : ℂ}
    (hex : ∀ x y : Fin D₁, ∀ α β : Fin D,
      (O_L₁ x * O_L₂ y) *ᵥ openMPV B α β = c • ((O_L₁' x * O_L₂' y) *ᵥ openMPV B α β)) :
    (glueHalfOperators hLR O_L₁ O_R₁ * glueHalfOperators hLR O_L₂ O_R₂) *ᵥ
        (fun σ ↦ MPTensor.mpv B σ) =
      c • ((glueHalfOperators hLR O_L₁' O_R₁ * glueHalfOperators hLR O_L₂' O_R₂) *ᵥ
        (fun σ ↦ MPTensor.mpv B σ)) := by
  have hmpv : ((fun σ ↦ MPTensor.mpv B σ) ∘ cutConfig hLR :
      (Fin L → Fin d) × (Fin R → Fin d) → ℂ) =
      ∑ α : Fin D, ∑ β : Fin D, (fun p : (Fin L → Fin d) × (Fin R → Fin d) ↦
        openMPV B α β p.1 * openMPV B β α p.2) := by
    funext ⟨σL, σR⟩
    simp only [Function.comp_apply, MPTensor.mpv_eq, MPTensor.coeff, ofFn_cutConfig,
      Kraus.evalWord_append, Matrix.trace, Matrix.diag, Matrix.mul_apply, openMPV,
      Finset.sum_apply]
  have heval : ∀ (A₁ A₂ : Fin D₁ → Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) (σL σR),
      ((glueHalfOperators hLR A₁ O_R₁ * glueHalfOperators hLR A₂ O_R₂) *ᵥ
        (fun σ ↦ MPTensor.mpv B σ)) (cutConfig hLR (σL, σR)) =
      ∑ x, ∑ y, ∑ α, ∑ β, ((A₁ x * A₂ y) *ᵥ openMPV B α β) σL *
        ((O_R₁ x * O_R₂ y) *ᵥ openMPV B β α) σR := by
    intro A₁ A₂ σL σR
    have hprod :
        glueHalfOperators hLR A₁ O_R₁ * glueHalfOperators hLR A₂ O_R₂ =
          (∑ x, ∑ y, (A₁ x * A₂ y) ⊗ₖ (O_R₁ x * O_R₂ y)).submatrix
            (cutConfig hLR).symm (cutConfig hLR).symm := by
      rw [glueHalfOperators, glueHalfOperators, Matrix.submatrix_mul_equiv]
      congr 1
      simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul]
      exact Finset.sum_comm
    rw [hprod, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_apply,
      Equiv.symm_apply_apply, hmpv]
    simp only [Matrix.sum_mulVec]
    simp only [Matrix.mulVec_sum, Finset.sum_apply, Matrix.kronecker_mulVec_mul]
  funext τ
  obtain ⟨⟨σL, σR⟩, rfl⟩ := (cutConfig hLR).surjective τ
  rw [Pi.smul_apply, smul_eq_mul, heval O_L₁ O_L₂, heval O_L₁' O_L₂', Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [congrFun (hex x y α β) σL, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Gluing any open-leg half-chain exchange against right half-chain operators with right
endpoint `F'` recovers the corresponding exchange of full `stringOperator`s. -/
private theorem stringOperator_swap_left_of_halfChain {D : ℕ} (B : MPSTensor d D)
    (T : MPOTensor d D₁) (E : Fin d → Fin d → Matrix (Fin 1) (Fin D₁) ℂ)
    (F' : Fin d → Fin d → Matrix (Fin D₁) (Fin 1) ℂ) {c : ℂ}
    {u v rL m₁ n₁ m₂ n₂ Ltot : ℕ}
    (h₁₁ : u + 1 + (v + 1 + rL + m₁) + 1 + n₁ = Ltot)
    (h₂₂ : (u + 1 + v) + 1 + (rL + m₂) + 1 + n₂ = Ltot)
    (h₂₁ : (u + 1 + v) + 1 + (rL + m₁) + 1 + n₁ = Ltot)
    (h₁₂ : u + 1 + (v + 1 + rL + m₂) + 1 + n₂ = Ltot)
    (hex : ∀ (hL₁ : (u + 1 + v) + 1 + rL = (u + 1 + v) + 1 + rL)
      (hL₂ : u + 1 + (v + 1 + rL) = (u + 1 + v) + 1 + rL) (b₁ b₂ : Fin D₁) (α β : Fin D),
      (leftHalfOperator T E b₁ u (v + 1 + rL) hL₂ *
          leftHalfOperator T E b₂ (u + 1 + v) rL hL₁) *ᵥ openMPV B α β =
        c • ((leftHalfOperator T E b₁ (u + 1 + v) rL hL₁ *
          leftHalfOperator T E b₂ u (v + 1 + rL) hL₂) *ᵥ openMPV B α β)) :
    (stringOperator T E F' u (v + 1 + rL + m₁) n₁ h₁₁ *
        stringOperator T E F' (u + 1 + v) (rL + m₂) n₂ h₂₂) *ᵥ (fun σ ↦ MPTensor.mpv B σ) =
      c • ((stringOperator T E F' (u + 1 + v) (rL + m₁) n₁ h₂₁ *
        stringOperator T E F' u (v + 1 + rL + m₂) n₂ h₁₂) *ᵥ (fun σ ↦ MPTensor.mpv B σ)) := by
  have hL₂ : u + 1 + (v + 1 + rL) = (u + 1 + v) + 1 + rL := by omega
  have hR₂ : m₂ + 1 + n₂ = m₁ + 1 + n₁ := by omega
  have hLR : ((u + 1 + v) + 1 + rL) + (m₁ + 1 + n₁) = Ltot := by omega
  have hg := glueHalfOperators_exchange B hLR
    (fun b ↦ leftHalfOperator T E b u (v + 1 + rL) hL₂)
    (fun b ↦ leftHalfOperator T E b (u + 1 + v) rL rfl)
    (fun b ↦ leftHalfOperator T E b (u + 1 + v) rL rfl)
    (fun b ↦ leftHalfOperator T E b u (v + 1 + rL) hL₂)
    (fun b ↦ rightHalfOperator T F' b m₁ n₁ rfl)
    (fun b ↦ rightHalfOperator T F' b m₂ n₂ hR₂) (hex rfl hL₂)
  rw [glueHalfOperators_leftHalfOperator_rightHalfOperator _ _ _ hL₂ rfl hLR h₁₁,
    glueHalfOperators_leftHalfOperator_rightHalfOperator _ _ _ rfl hR₂ hLR h₂₂,
    glueHalfOperators_leftHalfOperator_rightHalfOperator _ _ _ rfl rfl hLR h₂₁,
    glueHalfOperators_leftHalfOperator_rightHalfOperator _ _ _ hL₂ hR₂ hLR h₁₂] at hg
  exact hg

/-! ### Open-leg half-chain exchange for permuted blocks -/

namespace GroupFamily

variable {G X : Type*} [Group G] {F : GroupFamily G (Fin d)} [MulAction G X] {D : X → ℕ}
  {A : (x : X) → MPSTensor d (D x)}

namespace BlockActionData

variable (ad : BlockActionData F A)

/-- **Buffered right-absorption for action tensors** (`eq:Wdef`, arXiv:2405.00439,
`Papers/2405.00439/MPU-DW.tex` lines 581--639): whenever the trailing word `q` reaches the
residual nilpotency bound `F.bondDim g * D x ≤ |q| + 1`, the left action tensor `V_{g,x}` pulls
any leading word `c` out as `A_y^c`:
`V_{g,x} (O_g · A_x)^{c q} = A_y^c V_{g,x} (O_g · A_x)^q`. -/
theorem V_mul_evalWord_append_of_right_buffer
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {g : G} {x y : X} (hxy : g • x = y)
    (c q : List (Fin d)) (hq : F.bondDim g * D x ≤ q.length + 1) :
    castIndex D hxy * ad.V g x * Kraus.evalWord (actTensor (F.tensor g) (A x)) (c ++ q) =
      Kraus.evalWord (A y) c * (castIndex D hxy * ad.V g x) *
        Kraus.evalWord (actTensor (F.tensor g) (A x)) q := by
  have hred := isReduction_castIndex (ad.isReduction g x) hxy
  have hbnd := isReductionResidualNilpotencyBound_castIndex
    ((ad.isReduction g x).bondDim_isReductionResidualNilpotencyBound
      ((hperm g x).sameMPV₂Pos_actTensor (MPTensor.SameMPV₂Pos.refl _))) hxy
  exact hred.mul_evalWord_append_of_right_buffer hbnd c q hq

/-- A family `R` of right factors, one for each length, **absorbs** the tensor `B` from length `N`
on: the word of `B` on the leading sites can be pulled out of `R` on the left as soon as `N`
sites remain. -/
def Absorbs {D₀ m : ℕ} (B : MPSTensor d D₀)
    (R : (r : ℕ) → (Fin r → Fin d) → Matrix (Fin D₀) (Fin m) ℂ) (N : ℕ) : Prop :=
  ∀ (k r : ℕ) (μ : Fin k → Fin d) (ν : Fin r → Fin d), N ≤ r →
    R (k + r) (Fin.append μ ν) = Kraus.evalWord B (List.ofFn μ) * R r ν

omit [Group G] in
/-- The physical action on an absorbing family pulls out the word of the action tensor. -/
theorem Absorbs.physAct {D₀ m : ℕ} {B : MPSTensor d D₀}
    {R : (r : ℕ) → (Fin r → Fin d) → Matrix (Fin D₀) (Fin m) ℂ} {N : ℕ} (hR : Absorbs B R N)
    (T : MPOTensor d D₁) {k r : ℕ} (μ : Fin k → Fin d) (ν : Fin r → Fin d) (hr : N ≤ r) :
    physAct T (R (k + r)) (Fin.append μ ν) =
      Kraus.evalWord (actTensor T B) (List.ofFn μ) * physAct T (R r) ν := by
  rw [← physAct_evalWord, ← physAct_append]
  congr 1
  funext τ
  rw [← hR _ _ _ _ hr, Fin.append_castAdd_natAdd]

/-- The right factor `V_{g,x} (O_g · R)` produced when a half-chain operator of `g` acts on a
state with right factor `R` in the region of the block `x`. -/
noncomputable def actTail {g : G} {x y : X} (hxy : g • x = y) {m : ℕ}
    (R : (r : ℕ) → (Fin r → Fin d) → Matrix (Fin (D x)) (Fin m) ℂ) (r : ℕ)
    (ν : Fin r → Fin d) : Matrix (Fin (D y)) (Fin (F.bondDim g * m)) ℂ :=
  castIndex D hxy * ad.V g x * physAct (F.tensor g) (R r) ν

/-- If `R` absorbs `A x`, then `V_{g,x} (O_g · R)` absorbs `A (g • x)`, after a longer buffer. -/
theorem Absorbs.actTail (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {g : G}
    {x y : X} (hxy : g • x = y) {m N : ℕ}
    {R : (r : ℕ) → (Fin r → Fin d) → Matrix (Fin (D x)) (Fin m) ℂ} (hR : Absorbs (A x) R N) :
    Absorbs (A y) (ad.actTail hxy R) (F.bondDim g * D x + N) := by
  intro k r μ ν hr
  obtain ⟨r₁, rfl⟩ : ∃ r₁, r = r₁ + N := ⟨r - N, by omega⟩
  obtain ⟨⟨ν₁, ν₂⟩, rfl⟩ := (Fin.appendEquiv r₁ N).surjective ν
  change castIndex D hxy * ad.V g x * MPOTensor.physAct _ _ (Fin.append μ (Fin.append ν₁ ν₂)) =
    _ * (castIndex D hxy * ad.V g x * MPOTensor.physAct _ _ (Fin.append ν₁ ν₂))
  have h := ad.V_mul_evalWord_append_of_right_buffer hperm hxy (List.ofFn μ) (List.ofFn ν₁)
    (by simp only [List.length_ofFn]; omega)
  rw [hR.physAct _ _ _ (by omega), hR.physAct _ _ _ le_rfl]
  simp only [Kraus.evalWord_append, ← Matrix.mul_assoc] at h ⊢
  rw [h]

/-- **Action of a half-chain operator on a state with a right factor** (arXiv:2405.00439,
`Papers/2405.00439/MPU-DW.tex` lines 1451--1489): on the state `X p * A_x a * R μ`, the operator
at site `k` creates the domain wall `e₁` and replaces `R` by `V_{g,x} (O_g · R)`. -/
theorem leftHalfOperator_mulVec_actTail {g : G} {x y : X} {hxy : g • x = y}
    {E : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ}
    {e₁ : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ}
    (hEx : ∀ a, leftAct E (A x) a = e₁ a * (castIndex D hxy * ad.V g x))
    {k r L m₀ m : ℕ} (h : k + 1 + r = L) (Y : (Fin k → Fin d) → Matrix (Fin m₀) (Fin (D x)) ℂ)
    (R : (r : ℕ) → (Fin r → Fin d) → Matrix (Fin (D x)) (Fin m) ℂ) {ψ : (Fin L → Fin d) → ℂ}
    {α : Fin m₀} {β : Fin m}
    (hψ : ∀ p a μ, ψ (halfConfig h (p, a, μ)) = (Y p * A x a * R r μ) α β)
    (b : Fin (F.bondDim g)) (p : Fin k → Fin d) (a : Fin d) (μ : Fin r → Fin d) :
    (leftHalfOperator (F.tensor g) E b k r h *ᵥ ψ) (halfConfig h (p, a, μ)) =
      (Y p * e₁ a * ad.actTail hxy R r μ) α (finProdFinEquiv (b, β)) := by
  rw [leftHalfOperator_mulVec_entry _ _ _ h Y (A x) (R r) α β ψ hψ, hEx, actTail]
  simp only [Matrix.mul_assoc]

/-- **The local action on a domain wall, with an open right end**: against long words,
`V_{g,x} (O_g · A_x)^u (O_g · e) (O_g · A_y)^v = c A_{x'}^u e' V_{g,y} (O_g · A_y)^v`. -/
theorem IsDomainWallAction.exists_mul_evalWord_eq
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {g : G} {x y x' y' : X}
    {hx : g • x = x'} {hy : g • y = y'} {e : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ}
    {e' : Fin d → Matrix (Fin (D x')) (Fin (D y')) ℂ} {c : ℂ}
    (he : ad.IsDomainWallAction g hx hy e e' c) :
    ∃ N : ℕ, ∀ (u v : List (Fin d)) (i : Fin d), N ≤ u.length → N ≤ v.length →
      castIndex D hx * ad.V g x * Kraus.evalWord (actTensor (F.tensor g) (A x)) u *
          actRect (F.tensor g) e i * Kraus.evalWord (actTensor (F.tensor g) (A y)) v =
        c • (Kraus.evalWord (A x') u * e' i * (castIndex D hy * ad.V g y) *
          Kraus.evalWord (actTensor (F.tensor g) (A y)) v) := by
  obtain ⟨N₁, H⟩ := he.eq
  have hred := isReduction_castIndex (ad.isReduction g y) hy
  have hbnd := isReductionResidualNilpotencyBound_castIndex
    ((ad.isReduction g y).bondDim_isReductionResidualNilpotencyBound
      ((hperm g y).sameMPV₂Pos_actTensor (MPTensor.SameMPV₂Pos.refl _))) hy
  set M := N₁ + F.bondDim g * D y
  refine ⟨2 * M + 1, fun u v i hu hv ↦ ?_⟩
  obtain ⟨p, w, q, rfl, hp, hq, hw⟩ := v.exists_append_append_of_two_mul_lt (M := M) (by omega)
  have hext := hred.evalWord_mul_reduced_exterior_eq_evalWord_append hbnd p w q hw
    (by omega) (by omega)
  have habs := ad.V_mul_evalWord_append_of_right_buffer hperm hy (p ++ w) q (by omega)
  have key := congrArg (· * (Kraus.evalWord (A y') w * (castIndex D hy * ad.V g y) *
    Kraus.evalWord (actTensor (F.tensor g) (A y)) q)) (H u p i (by omega) (by omega))
  rw [Matrix.mul_assoc (Kraus.evalWord (A x') u * e' i), habs, ← hext]
  simp only [Kraus.evalWord_append, Matrix.smul_mul, Matrix.mul_assoc] at key ⊢
  exact key

omit [Group G] in
/-- A state `Y p * e a * R ρ`, split at one site, whose right factor `R` absorbs `B`, can be
split at any later site `b` that is followed by a long enough region. -/
theorem Absorbs.apply_halfConfig {D₀ D₂ m₀ m N u v r L : ℕ} {B : MPSTensor d D₀}
    {R : (r : ℕ) → (Fin r → Fin d) → Matrix (Fin D₀) (Fin m) ℂ} (hR : Absorbs B R N)
    (h₁ : (u + 1 + v) + 1 + r = L) (h₂ : u + 1 + (v + 1 + r) = L) (hr : N ≤ r)
    {Y : (Fin u → Fin d) → Matrix (Fin m₀) (Fin D₂) ℂ} {e : Fin d → Matrix (Fin D₂) (Fin D₀) ℂ}
    {ψ : (Fin L → Fin d) → ℂ} {α : Fin m₀} {β : Fin m}
    (hψ : ∀ p a ρ, ψ (halfConfig h₂ (p, a, ρ)) = (Y p * e a * R _ ρ) α β)
    (P : Fin (u + 1 + v) → Fin d) (b : Fin d) (ν : Fin r → Fin d) :
    ψ (halfConfig h₁ (P, b, ν)) =
      (Y ((halfSplit u v).symm P).1 * e ((halfSplit u v).symm P).2.1 *
        Kraus.evalWord B (List.ofFn ((halfSplit u v).symm P).2.2) * B b * R r ν) α β := by
  obtain ⟨⟨p, a, μ⟩, rfl⟩ := (halfSplit u v).surjective P
  have hν : halfSplit v r (μ, b, ν) = Fin.append (Fin.append μ ![b]) ν := rfl
  rw [← halfConfig_halfSplit h₁ h₂, hψ, hν, hR _ _ _ _ hr, List.ofFn_fin_append,
    Kraus.evalWord_append, Equiv.symm_apply_apply]
  simp [Matrix.mul_assoc]

section Exchange

variable (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {g : G} {x y z : X}
  {hxy : g • x = y} {hyz : g • y = z}
  {E : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ}
  {e₁ : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ} {e₂ : Fin d → Matrix (Fin (D y)) (Fin (D z)) ℂ}
  (hEx : ∀ a, leftAct E (A x) a = e₁ a * (castIndex D hxy * ad.V g x))
  (hEy : ∀ a, leftAct E (A y) a = e₂ a * (castIndex D hyz * ad.V g y))

/-- The right factor of the open-boundary state after one half-chain operator:
`V_{g,x} (O_g · A_x)^ν`. -/
noncomputable def wallTail (hxy : g • x = y) :
    (r : ℕ) → (Fin r → Fin d) → Matrix (Fin (D y)) (Fin (F.bondDim g * D x)) ℂ :=
  ad.actTail hxy fun _ ν ↦ Kraus.evalWord (A x) (List.ofFn ν)

include hperm in
/-- The right factor after one half-chain operator absorbs the next block tensor. -/
theorem absorbs_wallTail (hxy : g • x = y) :
    Absorbs (A y) (ad.wallTail hxy) (F.bondDim g * D x) :=
  Absorbs.actTail ad hperm hxy (N := 0) fun _ _ μ ν _ ↦ by
    rw [List.ofFn_fin_append, Kraus.evalWord_append]

include hEx in
/-- One half-chain operator on the open-boundary state. -/
theorem leftHalfOperator_mulVec_openMPV {k r L : ℕ} (h : k + 1 + r = L)
    (b : Fin (F.bondDim g)) (α β : Fin (D x)) (p : Fin k → Fin d) (a : Fin d)
    (μ : Fin r → Fin d) :
    (leftHalfOperator (F.tensor g) E b k r h *ᵥ openMPV (A x) α β) (halfConfig h (p, a, μ)) =
      (Kraus.evalWord (A x) (List.ofFn p) * e₁ a * ad.wallTail hxy r μ) α
        (finProdFinEquiv (b, β)) := by
  rw [wallTail, ad.leftHalfOperator_mulVec_actTail hEx h
    (fun p ↦ Kraus.evalWord (A x) (List.ofFn p)) (fun _ ν ↦ Kraus.evalWord (A x) (List.ofFn ν))
    (openMPV_halfConfig (A x) α β h)]

/-- **Action of one open-leg half-chain operator on `openMPV (A x) α β`** (arXiv:2405.00439,
`Papers/2405.00439/MPU-DW.tex` lines 1451--1489): whenever the right tail `ν₂` of length `r₂`
reaches the residual nilpotency bound `F.bondDim g * D x ≤ r₂ + 1`, the half-chain operator
creates the domain wall `e₁` at site `k`, reduces the `r₁` sites to its right onto `A y`, and
leaves the right-cut tail `V_{g,x} (O_g · A_x)^{ν₂}` carrying the open bond `b`. -/
theorem leftHalfOperator_mulVec_openMPV_apply
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {g : G} {x y : X} (hxy : g • x = y)
    {E : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ}
    {e₁ : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ}
    (hEx : ∀ a, leftAct E (A x) a = e₁ a * (castIndex D hxy * ad.V g x))
    {k r₁ r₂ L : ℕ} (h : k + 1 + (r₁ + r₂) = L) (hr₂ : F.bondDim g * D x ≤ r₂ + 1)
    (b : Fin (F.bondDim g)) (α β : Fin (D x)) (p : Fin k → Fin d) (a : Fin d)
    (ν₁ : Fin r₁ → Fin d) (ν₂ : Fin r₂ → Fin d) :
    (leftHalfOperator (F.tensor g) E b k (r₁ + r₂) h *ᵥ openMPV (A x) α β)
        (halfConfig h (p, a, Fin.append ν₁ ν₂)) =
      (Kraus.evalWord (A x) (List.ofFn p) * e₁ a * Kraus.evalWord (A y) (List.ofFn ν₁) *
        (castIndex D hxy * ad.V g x *
          Kraus.evalWord (actTensor (F.tensor g) (A x)) (List.ofFn ν₂)))
        α (finProdFinEquiv (b, β)) := by
  have habs := ad.V_mul_evalWord_append_of_right_buffer hperm hxy (List.ofFn ν₁) (List.ofFn ν₂)
    (by simpa using hr₂)
  rw [ad.leftHalfOperator_mulVec_openMPV hEx, wallTail, actTail, physAct_evalWord,
    List.ofFn_fin_append, habs]
  simp only [Matrix.mul_assoc]

include hperm hEx hEy in
/-- **Two half-chain operators applied in the order of their sites**, the left one first: the
second operator acts in the region of `A_y`, and the state has the two domain walls `e₁`, `e₂`. -/
theorem leftHalfOperator_mul_mulVec_openMPV {u v r L : ℕ} (h₁ : (u + 1 + v) + 1 + r = L)
    (h₂ : u + 1 + (v + 1 + r) = L) (hr : F.bondDim g * D x ≤ r) (b₁ b₂ : Fin (F.bondDim g))
    (α β : Fin (D x)) (P : Fin (u + 1 + v) → Fin d) (b : Fin d) (ν : Fin r → Fin d) :
    ((leftHalfOperator (F.tensor g) E b₁ (u + 1 + v) r h₁ *
        leftHalfOperator (F.tensor g) E b₂ u (v + 1 + r) h₂) *ᵥ openMPV (A x) α β)
        (halfConfig h₁ (P, b, ν)) =
      (wallChain (A x) e₁ (A y) P * e₂ b * ad.actTail hyz (ad.wallTail hxy) r ν) α
        (finProdFinEquiv (b₁, finProdFinEquiv (b₂, β))) := by
  rw [← Matrix.mulVec_mulVec]
  have hφ := (ad.absorbs_wallTail hperm hxy).apply_halfConfig h₁ h₂ hr
    (ad.leftHalfOperator_mulVec_openMPV hEx h₂ b₂ α β)
  rw [ad.leftHalfOperator_mulVec_actTail hEy h₁ (wallChain (A x) e₁ (A y)) (ad.wallTail hxy) hφ]

include hperm hEx hEy in
/-- **Generic open-leg exchange of two half-chain operators** (arXiv:2405.00439, `eq:z2int`,
`Papers/2405.00439/MPU-DW.tex` lines 1493--1656, and Section IV.B, lines 1984--2006): for
any left endpoint tensor `E` acting on `A x` by `e₁ V_{g,x}` and on `A y` by `e₂ V_{g,y}`,
where `g` carries `e₁` to `e₂` with phase `c`, and for sites `j < i` separated from each other
and from the right cut by a fixed buffer,
`O^{[j]}_{b₁} O^{[i]}_{b₂} |ψ_{A_x}⟩_{α,β} = c • O^{[i]}_{b₁} O^{[j]}_{b₂} |ψ_{A_x}⟩_{α,β}`
for all open operator legs `b₁`, `b₂` and all open state boundaries `α`, `β`. -/
theorem leftHalfOperator_mul_leftHalfOperator_mulVec_openMPV {c : ℂ}
    (he₁ : ad.IsDomainWallAction g hxy hyz e₁ e₂ c) :
    ∃ N : ℕ, ∀ (u v r L : ℕ) (h₁ : (u + 1 + v) + 1 + r = L) (h₂ : u + 1 + (v + 1 + r) = L),
      N ≤ v → N ≤ r → ∀ (b₁ b₂ : Fin (F.bondDim g)) (α β : Fin (D x)),
      (leftHalfOperator (F.tensor g) E b₁ u (v + 1 + r) h₂ *
          leftHalfOperator (F.tensor g) E b₂ (u + 1 + v) r h₁) *ᵥ openMPV (A x) α β =
        c • ((leftHalfOperator (F.tensor g) E b₁ (u + 1 + v) r h₁ *
          leftHalfOperator (F.tensor g) E b₂ u (v + 1 + r) h₂) *ᵥ openMPV (A x) α β) := by
  obtain ⟨N, H⟩ := he₁.exists_mul_evalWord_eq ad hperm
  refine ⟨N + F.bondDim g * D x, fun u v r L h₁ h₂ hv hr b₁ b₂ α β ↦ funext fun τ ↦ ?_⟩
  obtain ⟨⟨p, a, ρ⟩, rfl⟩ := (halfConfig h₂).surjective τ
  obtain ⟨⟨μ, b, ν⟩, rfl⟩ := (halfSplit v r).surjective ρ
  -- `O^{[i]}` acts first, and `O^{[j]}` then passes over the wall `e₁`
  rw [Pi.smul_apply, ← Matrix.mulVec_mulVec, leftHalfOperator_mulVec_entry _ _ _ h₂
    (fun p ↦ Kraus.evalWord (A x) (List.ofFn p)) (A x)
    (fun ρ ↦ Kraus.evalWord (A x) (List.ofFn ((halfSplit v r).symm ρ).1) *
      e₁ ((halfSplit v r).symm ρ).2.1 * ad.wallTail hxy r ((halfSplit v r).symm ρ).2.2)
    α (finProdFinEquiv (b₂, β)) _ (fun p a ρ ↦ ?_), hEx,
    physAct_halfSplit _ (fun μ ↦ Kraus.evalWord (A x) (List.ofFn μ)) e₁ (ad.wallTail hxy r),
    physAct_evalWord]
  · obtain ⟨r₁, rfl⟩ : ∃ r₁, r = r₁ + F.bondDim g * D x := ⟨r - F.bondDim g * D x, by omega⟩
    obtain ⟨ν₁, ν₂, rfl⟩ : ∃ ν₁ ν₂, ν = Fin.append ν₁ ν₂ :=
      ⟨_, _, (Fin.append_castAdd_natAdd (f := ν)).symm⟩
    have key := H (List.ofFn μ) (List.ofFn ν₁) b (by simp; omega) (by simp; omega)
    rw [halfConfig_halfSplit h₁ h₂, ad.leftHalfOperator_mul_mulVec_openMPV hperm hEx hEy h₁ h₂
      (by omega), actTail]
    have hP : halfSplit u v (p, a, μ) = Fin.append (Fin.append p ![a]) μ := rfl
    rw [hP, (ad.absorbs_wallTail hperm hxy).physAct _ _ _ le_rfl, wallChain_append]
    simpa only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply] using
      congrArg (fun Z ↦ (Kraus.evalWord (A x) (List.ofFn p) * e₁ a * Z *
        physAct (F.tensor g) (ad.wallTail hxy _) ν₂) α
          (finProdFinEquiv (b₁, finProdFinEquiv (b₂, β)))) key
  · obtain ⟨⟨μ, b, ν⟩, rfl⟩ := (halfSplit v r).surjective ρ
    have hP : halfSplit u v (p, a, μ) = Fin.append (Fin.append p ![a]) μ := rfl
    rw [halfConfig_halfSplit h₁ h₂, ad.leftHalfOperator_mulVec_openMPV hEx,
      Equiv.symm_apply_apply, hP, List.ofFn_fin_append, List.ofFn_fin_append]
    simp [Kraus.evalWord_append, Matrix.mul_assoc]

end Exchange

/-! ### The `ℤ₂` / two-block half-chain operators (`eq:z2int`) -/

section TwoBlock

variable {g : G} {x y : X} (hxy : g • x = y) (hyx : g • y = x)
  (Âx : Fin d → Matrix (Fin (D x)) (Fin (D x)) ℂ) (Ây : Fin d → Matrix (Fin (D y)) (Fin (D y)) ℂ)
  (eAB : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ) (eBA : Fin d → Matrix (Fin (D y)) (Fin (D x)) ℂ)

/-- **The open-leg domain-wall half-chain operator** `O^{[i]}_x` (arXiv:2405.00439, Section
III.F, `Papers/2405.00439/MPU-DW.tex` lines 1431--1450): left endpoint `wallLeftEndpoint` at
site `k`, bulk tensor `O_g` on the `r` sites to its right, and open operator virtual bond `b`
at the right cut. -/
noncomputable def wallHalfChain (g : G) {x y : X} (hxy : g • x = y) (hyx : g • y = x)
    (Âx : Fin d → Matrix (Fin (D x)) (Fin (D x)) ℂ) (Ây : Fin d → Matrix (Fin (D y)) (Fin (D y)) ℂ)
    (eAB : Fin d → Matrix (Fin (D x)) (Fin (D y)) ℂ)
    (eBA : Fin d → Matrix (Fin (D y)) (Fin (D x)) ℂ) (b : Fin (F.bondDim g)) {L : ℕ} (k r : ℕ)
    (h : k + 1 + r = L) : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ :=
  leftHalfOperator (F.tensor g) (ad.wallLeftEndpoint g hxy hyx Âx Ây eAB eBA) b k r h

variable {hxy hyx Âx Ây eAB eBA}

/-- **Open-leg exchange of two domain-wall half-chain operators on `|ψ_A⟩`** (arXiv:2405.00439,
`eq:z2int`, `Papers/2405.00439/MPU-DW.tex` lines 1493--1656): for `j < i` (at `u` and
`u + 1 + v`),
`O^{[j]}_{b₁} O^{[i]}_{b₂} |ψ_A⟩_{α,β} = c_{AB} O^{[i]}_{b₁} O^{[j]}_{b₂} |ψ_A⟩_{α,β}`
for all open operator legs `b₁`, `b₂` and all open state boundaries `α`, `β`, whenever the
regions between `j` and `i` and between `i` and the cut are longer than a fixed buffer. -/
theorem wallHalfChain_mul_wallHalfChain_mulVec_openMPV_left
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {cAB : ℂ}
    (hAB : ad.IsDomainWallAction g hxy hyx eAB eBA cAB) :
    ∃ N : ℕ, ∀ (u v r L : ℕ) (h₁ : (u + 1 + v) + 1 + r = L) (h₂ : u + 1 + (v + 1 + r) = L),
      N ≤ v → N ≤ r → ∀ (b₁ b₂ : Fin (F.bondDim g)) (α β : Fin (D x)),
      (ad.wallHalfChain g hxy hyx Âx Ây eAB eBA b₁ u (v + 1 + r) h₂ *
          ad.wallHalfChain g hxy hyx Âx Ây eAB eBA b₂ (u + 1 + v) r h₁) *ᵥ
          openMPV (A x) α β =
        cAB • ((ad.wallHalfChain g hxy hyx Âx Ây eAB eBA b₁ (u + 1 + v) r h₁ *
          ad.wallHalfChain g hxy hyx Âx Ây eAB eBA b₂ u (v + 1 + r) h₂) *ᵥ
            openMPV (A x) α β) :=
  ad.leftHalfOperator_mul_leftHalfOperator_mulVec_openMPV hperm
    (leftAct_wallLeftEndpoint_left ad hÂ) (leftAct_wallLeftEndpoint_right ad hÂ) hAB

/-- **Open-leg exchange of two domain-wall half-chain operators on `|ψ_B⟩`** (arXiv:2405.00439,
`Papers/2405.00439/MPU-DW.tex` line 1656): for `j < i`,
`O^{[j]}_{b₁} O^{[i]}_{b₂} |ψ_B⟩_{α,β} = c_{BA} O^{[i]}_{b₁} O^{[j]}_{b₂} |ψ_B⟩_{α,β}`
for all open operator legs `b₁`, `b₂` and all open state boundaries `α`, `β`. -/
theorem wallHalfChain_mul_wallHalfChain_mulVec_openMPV_right
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {cBA : ℂ}
    (hBA : ad.IsDomainWallAction g hyx hxy eBA eAB cBA) :
    ∃ N : ℕ, ∀ (u v r L : ℕ) (h₁ : (u + 1 + v) + 1 + r = L) (h₂ : u + 1 + (v + 1 + r) = L),
      N ≤ v → N ≤ r → ∀ (b₁ b₂ : Fin (F.bondDim g)) (α β : Fin (D y)),
      (ad.wallHalfChain g hxy hyx Âx Ây eAB eBA b₁ u (v + 1 + r) h₂ *
          ad.wallHalfChain g hxy hyx Âx Ây eAB eBA b₂ (u + 1 + v) r h₁) *ᵥ
          openMPV (A y) α β =
        cBA • ((ad.wallHalfChain g hxy hyx Âx Ây eAB eBA b₁ (u + 1 + v) r h₁ *
          ad.wallHalfChain g hxy hyx Âx Ây eAB eBA b₂ u (v + 1 + r) h₂) *ᵥ
            openMPV (A y) α β) :=
  ad.leftHalfOperator_mul_leftHalfOperator_mulVec_openMPV hperm
    (leftAct_wallLeftEndpoint_right ad hÂ) (leftAct_wallLeftEndpoint_left ad hÂ) hBA

/-- **Gluing recovery of periodic string exchange** (arXiv:2405.00439, `eq:z2int`,
`Papers/2405.00439/MPU-DW.tex` line 1489): contracting the open-leg half-chain exchange on
`[0, L)` with right half-chain operators closing at arbitrary sites `L + m₁`, `L + m₂` recovers
`O^{[j, r₁]} O^{[i, r₂]} |ψ_A⟩ = c_{AB} O^{[i, r₁]} O^{[j, r₂]} |ψ_A⟩` for both orders of
`r₁`, `r₂` (and even `r₁ = r₂`), without requiring `IsDomainWallAction` on `e_{BA}` or any
buffer between `r₁` and `r₂`. -/
theorem wallString_swap_left_of_halfChain
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hÂ : IsSeparatingLeftInverse Âx Ây (A x) (A y)) {cAB : ℂ}
    (hAB : ad.IsDomainWallAction g hxy hyx eAB eBA cAB) :
    ∃ N : ℕ, ∀ (u v rL m₁ n₁ m₂ n₂ Ltot : ℕ)
      (h₁₁ : u + 1 + (v + 1 + rL + m₁) + 1 + n₁ = Ltot)
      (h₂₂ : (u + 1 + v) + 1 + (rL + m₂) + 1 + n₂ = Ltot)
      (h₂₁ : (u + 1 + v) + 1 + (rL + m₁) + 1 + n₁ = Ltot)
      (h₁₂ : u + 1 + (v + 1 + rL + m₂) + 1 + n₂ = Ltot),
      N ≤ v → N ≤ rL →
      (ad.wallString g hxy hyx Âx Ây eAB eBA u (v + 1 + rL + m₁) n₁ h₁₁ *
          ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + v) (rL + m₂) n₂ h₂₂) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ) =
        cAB • ((ad.wallString g hxy hyx Âx Ây eAB eBA (u + 1 + v) (rL + m₁) n₁ h₂₁ *
          ad.wallString g hxy hyx Âx Ây eAB eBA u (v + 1 + rL + m₂) n₂ h₁₂) *ᵥ
            (fun σ ↦ MPTensor.mpv (A x) σ)) := by
  obtain ⟨N, hN⟩ := ad.wallHalfChain_mul_wallHalfChain_mulVec_openMPV_left hperm hÂ hAB
  exact ⟨N, fun u v rL m₁ n₁ m₂ n₂ Ltot h₁₁ h₂₂ h₂₁ h₁₂ hv hr ↦
    stringOperator_swap_left_of_halfChain (A x) (F.tensor g)
      (ad.wallLeftEndpoint g hxy hyx Âx Ây eAB eBA)
      (ad.wallRightEndpoint g hxy hyx Âx Ây eAB eBA) h₁₁ h₂₂ h₂₁ h₁₂
      (fun hL₁ hL₂ ↦ hN u v rL _ hL₁ hL₂ hv hr)⟩

end TwoBlock

/-! ### Finite-group half-chain operators (Section IV.B) -/

section GroupFamilyHalfChain

variable [Fintype X] (g : G)
  (Â : (x : X) → Fin d → Matrix (Fin (D x)) (Fin (D x)) ℂ)
  (e : (y z : X) → Fin d → Matrix (Fin (D y)) (Fin (D z)) ℂ)

/-- **The open-leg `g`-domain-wall half-chain operator** `O^{[i]}_{g,a}` (arXiv:2405.00439,
Section IV.B, `Papers/2405.00439/MPU-DW.tex` lines 1984--1998): left endpoint
`groupWallLeftEndpoint` at site `k`, bulk tensor `O_g` on the `r` sites to its right, and open
operator virtual bond `a` at the right cut. -/
noncomputable def groupWallHalfChain (a : Fin (F.bondDim g)) {L : ℕ} (k r : ℕ)
    (h : k + 1 + r = L) : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ :=
  leftHalfOperator (F.tensor g) (ad.groupWallLeftEndpoint g Â e) a k r h

variable {g Â e} {B : G → X → X → ℂ}

/-- **Open-leg exchange of two `g`-domain-wall half-chain operators** (arXiv:2405.00439,
Section IV.B, `Papers/2405.00439/MPU-DW.tex` lines 2000--2005): for `j < i` (at `u` and
`u + 1 + v`),
`O^{[j]}_{g,a} O^{[i]}_{g,b} |ψ_{A_x}⟩_{α,β} = B^g_{x,gx} O^{[i]}_{g,a} O^{[j]}_{g,b}
|ψ_{A_x}⟩_{α,β}`
for all open operator legs `a`, `b` and all open state boundaries `α`, `β`. -/
theorem groupWallHalfChain_mul_groupWallHalfChain_mulVec_openMPV
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hÂ : IsSeparatingLeftInverseFamily Â A) (hB : ad.IsDomainWallFamily e B) (x : X) :
    ∃ N : ℕ, ∀ (u v r L : ℕ) (h₁ : (u + 1 + v) + 1 + r = L) (h₂ : u + 1 + (v + 1 + r) = L),
      N ≤ v → N ≤ r → ∀ (a b : Fin (F.bondDim g)) (α β : Fin (D x)),
      (ad.groupWallHalfChain g Â e a u (v + 1 + r) h₂ *
          ad.groupWallHalfChain g Â e b (u + 1 + v) r h₁) *ᵥ openMPV (A x) α β =
        B g x (g • x) • ((ad.groupWallHalfChain g Â e a (u + 1 + v) r h₁ *
          ad.groupWallHalfChain g Â e b u (v + 1 + r) h₂) *ᵥ openMPV (A x) α β) :=
  ad.leftHalfOperator_mul_leftHalfOperator_mulVec_openMPV hperm
    (fun s ↦ by simpa using leftAct_groupWallLeftEndpoint ad hÂ x s)
    (fun s ↦ by simpa using leftAct_groupWallLeftEndpoint ad hÂ (g • x) s)
    (hB g x (g • x))

/-- **Gluing recovery of periodic `g`-string exchange** (arXiv:2405.00439, Section IV.B,
`Papers/2405.00439/MPU-DW.tex` lines 2000--2005): contracting the open-leg `g`-half-chain
exchange with right half-chain operators closing at arbitrary sites beyond the cut recovers
`O_g^{[j, r₁]} O_g^{[i, r₂]} |ψ_{A_x}⟩ = B^g_{x,gx} O_g^{[i, r₁]} O_g^{[j, r₂]} |ψ_{A_x}⟩`. -/
theorem groupWallString_swap_left_of_halfChain
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hÂ : IsSeparatingLeftInverseFamily Â A) (hB : ad.IsDomainWallFamily e B) (x : X) :
    ∃ N : ℕ, ∀ (u v rL m₁ n₁ m₂ n₂ Ltot : ℕ)
      (h₁₁ : u + 1 + (v + 1 + rL + m₁) + 1 + n₁ = Ltot)
      (h₂₂ : (u + 1 + v) + 1 + (rL + m₂) + 1 + n₂ = Ltot)
      (h₂₁ : (u + 1 + v) + 1 + (rL + m₁) + 1 + n₁ = Ltot)
      (h₁₂ : u + 1 + (v + 1 + rL + m₂) + 1 + n₂ = Ltot),
      N ≤ v → N ≤ rL →
      (ad.groupWallString g Â e u (v + 1 + rL + m₁) n₁ h₁₁ *
          ad.groupWallString g Â e (u + 1 + v) (rL + m₂) n₂ h₂₂) *ᵥ
          (fun σ ↦ MPTensor.mpv (A x) σ) =
        B g x (g • x) • ((ad.groupWallString g Â e (u + 1 + v) (rL + m₁) n₁ h₂₁ *
          ad.groupWallString g Â e u (v + 1 + rL + m₂) n₂ h₁₂) *ᵥ
            (fun σ ↦ MPTensor.mpv (A x) σ)) := by
  obtain ⟨N, hN⟩ := ad.groupWallHalfChain_mul_groupWallHalfChain_mulVec_openMPV hperm hÂ hB x
  exact ⟨N, fun u v rL m₁ n₁ m₂ n₂ Ltot h₁₁ h₂₂ h₂₁ h₁₂ hv hr ↦
    stringOperator_swap_left_of_halfChain (A x) (F.tensor g)
      (ad.groupWallLeftEndpoint g Â e) (ad.groupWallRightEndpoint g Â e) h₁₁ h₂₂ h₂₁ h₁₂
      (fun hL₁ hL₂ ↦ hN u v rL _ hL₁ hL₂ hv hr)⟩

end GroupFamilyHalfChain

end BlockActionData

end GroupFamily

end MPOTensor
