/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.CyclicWindow
public import TNLean.MPS.Tensor.GroundSpace.GroundSpace

/-!
# Spin chains: site operators, the exchange interaction and the total spin

For a family \(S=(S^x,S^y,S^z)\) of \(d\times d\) matrices, the operator
\(S^\alpha_j\) acting on site \(j\) of a chain of \(N\) sites, the exchange
interaction \(\mathbf S_j\cdot\mathbf S_k=\sum_\alpha S^\alpha_jS^\alpha_k\), and the
squared total spin \(\mathbf S^2=\sum_\alpha\bigl(\sum_jS^\alpha_j\bigr)^2\), all acting
on coefficient vectors. The spin-\(\tfrac12\) and spin-\(1\) chains instantiate
these with their spin operators.

## Main definitions
* `MPSTensor.siteOperator` : a one-site operator acting on site \(j\) of a chain
* `MPSTensor.spinExchange` : the exchange \(\mathbf S_j\cdot\mathbf S_k\)
* `MPSTensor.totalSpin`, `MPSTensor.totalSpinSq` : the total spin components and
  the squared total spin

## Main results
* `MPSTensor.spinExchange_apply` : the coordinate formula of the exchange
* `MPSTensor.spinExchange_comm` : \(\mathbf S_j\cdot\mathbf S_k=\mathbf S_k\cdot\mathbf S_j\)
* `MPSTensor.spinExchange_self` : the coincident-site exchange is the Casimir value
  \(c\) when \(\sum_\alpha(S^\alpha)^2=c\)
* `MPSTensor.totalSpinSq_eq` : \(\mathbf S^2=cN+\sum_{j\ne k}\mathbf S_j\cdot\mathbf S_k\)
* `MPSTensor.cyclicRestrictₗ_spinExchange` : restricting a periodic chain to the
  window \(i,i+1\) turns \(\mathbf S_i\cdot\mathbf S_{i+1}\) into the exchange of a
  two-site chain
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix Finset

noncomputable section

namespace MPSTensor

variable {d N : ℕ}

/-- The operator \(X_j\) acting as the one-site matrix \(X\) on site \(j\) of a chain
of \(N\) sites: \((X_j\psi)(\sigma)=\sum_aX_{\sigma_ja}\,\psi(\sigma\text{ with }\sigma_j=a)\). -/
def siteOperator (X : Matrix (Fin d) (Fin d) ℂ) (j : Fin N) :
    NSiteSpace (Fin d) N →ₗ[ℂ] NSiteSpace (Fin d) N where
  toFun ψ σ := ∑ a, X (σ j) a * ψ (Function.update σ j a)
  map_add' ψ φ := by
    ext σ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring

/-- The coordinate formula for a site operator. -/
lemma siteOperator_apply (X : Matrix (Fin d) (Fin d) ℂ) (j : Fin N) (ψ : NSiteSpace (Fin d) N)
    (σ : Cfg d N) :
    siteOperator X j ψ σ = ∑ a, X (σ j) a * ψ (Function.update σ j a) := rfl

/-- The exchange interaction \(\mathbf S_j\cdot\mathbf S_k=\sum_\alpha S^\alpha_jS^\alpha_k\)
of two sites of a chain of \(N\) sites for the operator family \(S\).
The composition also applies when the two sites coincide. -/
def spinExchange (S : Fin 3 → Matrix (Fin d) (Fin d) ℂ) (j k : Fin N) :
    NSiteSpace (Fin d) N →ₗ[ℂ] NSiteSpace (Fin d) N :=
  ∑ α, siteOperator (S α) j ∘ₗ siteOperator (S α) k

/-- The coordinate formula of the exchange, with the sum over the three spin
components carried out inside the coefficient, for distinct sites. -/
lemma spinExchange_apply (S : Fin 3 → Matrix (Fin d) (Fin d) ℂ) (j k : Fin N)
    (hjk : j ≠ k)
    (ψ : NSiteSpace (Fin d) N) (σ : Cfg d N) :
    spinExchange S j k ψ σ =
      ∑ a, ∑ b, (∑ α, S α (σ j) a * S α (σ k) b) *
        ψ (Function.update (Function.update σ j a) k b) := by
  simp only [spinExchange, LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply,
    siteOperator_apply, Function.update_of_ne hjk.symm, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

/-- The exchange of two distinct sites is symmetric in the two sites. -/
theorem spinExchange_comm (S : Fin 3 → Matrix (Fin d) (Fin d) ℂ) {j k : Fin N}
    (hjk : j ≠ k) : spinExchange S j k = spinExchange S k j := by
  refine LinearMap.ext fun ψ => funext fun σ => ?_
  rw [spinExchange_apply S j k hjk, spinExchange_apply S k j hjk.symm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Function.update_comm hjk.symm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- On a single site, \(\sum_\alpha S^\alpha_jS^\alpha_j=c\) when the one-site
matrices satisfy \(\sum_\alpha(S^\alpha)^2=c\). -/
theorem spinExchange_self (S : Fin 3 → Matrix (Fin d) (Fin d) ℂ) {c : ℂ}
    (hS : ∑ α, S α * S α = c • 1) (j : Fin N) :
    spinExchange S j j = c • LinearMap.id := by
  refine LinearMap.ext fun ψ => funext fun σ => ?_
  simp only [spinExchange, LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply,
    siteOperator_apply, Function.update_self, Function.update_idem, Finset.mul_sum, ← mul_assoc,
    LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∀ α : Fin 3, (∑ a, ∑ b, S α (σ j) a * S α a b * ψ (Function.update σ j b)) =
      ∑ b, (S α * S α) (σ j) b * ψ (Function.update σ j b) := fun α => by
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Finset.sum_mul]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Matrix.sum_apply, hS, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Function.update_eq_self]

/-- The total spin component \(S^\alpha=\sum_jS^\alpha_j\) of a chain of \(N\) sites. -/
def totalSpin (S : Fin 3 → Matrix (Fin d) (Fin d) ℂ) (α : Fin 3) :
    NSiteSpace (Fin d) N →ₗ[ℂ] NSiteSpace (Fin d) N :=
  ∑ j, siteOperator (S α) j

/-- The squared total spin \(\mathbf S^2=\sum_\alpha(S^\alpha)^2\) of a chain of
\(N\) sites, with \(S^\alpha=\sum_jS^\alpha_j\). For the spin-\(s\) operators its
eigenvalue on the states of total spin \(t\) is \(t(t+1)\). -/
def totalSpinSq (S : Fin 3 → Matrix (Fin d) (Fin d) ℂ) : NSiteSpace (Fin d) N →ₗ[ℂ] NSiteSpace
    (Fin d) N :=
  ∑ α, totalSpin S α ∘ₗ totalSpin S α

/-- The squared total spin is the Casimir value \(c\) per site plus the exchange of
every ordered pair of distinct sites, when \(\sum_\alpha(S^\alpha)^2=c\):
\(\mathbf S^2=\sum_{j,k}\mathbf S_j\cdot\mathbf S_k\), where
\(\mathbf S_j\cdot\mathbf S_j=c\). -/
theorem totalSpinSq_eq (S : Fin 3 → Matrix (Fin d) (Fin d) ℂ) {c : ℂ}
    (hS : ∑ α, S α * S α = c • 1) :
    (totalSpinSq S : NSiteSpace (Fin d) N →ₗ[ℂ] NSiteSpace (Fin d) N) =
      ∑ j, ∑ k, if j = k then c • LinearMap.id else spinExchange S j k := by
  simp only [totalSpinSq, totalSpin, ← Module.End.mul_eq_comp, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · subst h; exact spinExchange_self S hS j
  · rfl

/-- Restricting to the cyclic window of sites \(i,i+1\) intertwines the exchange of
these two sites with the exchange of a two-site chain. -/
lemma cyclicRestrictₗ_spinExchange (S : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (hN2 : 2 ≤ N) (i : Fin N) (τ : Cfg d N) (ψ : NSiteSpace (Fin d) N) :
    cyclicRestrictₗ 2 i τ (spinExchange S i (cyclicForwardSite i 1) ψ) =
      spinExchange S 0 1 (cyclicRestrictₗ 2 i τ ψ) := by
  ext ω
  have h0 : replaceWindow 2 i τ ω i = ω 0 := by
    simpa [cyclicForwardSite_zero] using replaceWindow_cyclicForwardSite hN2 i τ ω 0
  have h1 : replaceWindow 2 i τ ω (cyclicForwardSite i 1) = ω 1 :=
    replaceWindow_cyclicForwardSite hN2 i τ ω 1
  have hu : ∀ a b : Fin d, Function.update (Function.update (replaceWindow 2 i τ ω) i a)
      (cyclicForwardSite i 1) b =
        replaceWindow 2 i τ (Function.update (Function.update ω 0 a) 1 b) := fun a b => by
    have e0 := update_replaceWindow hN2 i τ ω 0 a
    have e1 := update_replaceWindow hN2 i τ (Function.update ω 0 a) 1 b
    simp only [Fin.val_zero, cyclicForwardSite_zero, Fin.val_one] at e0 e1
    rw [e0, e1]
  have hi : i ≠ cyclicForwardSite i 1 := by
    intro h
    have hoff : 0 = N - 1 := by simpa [← h] using cyclicForwardSite_one_offset i
    omega
  simp only [cyclicRestrictₗ_apply, spinExchange_apply S _ _ hi,
    spinExchange_apply S (0 : Fin 2) 1 (by decide), h0, h1, hu]

end MPSTensor

end
