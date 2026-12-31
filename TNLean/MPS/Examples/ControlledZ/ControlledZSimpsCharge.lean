/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.ControlledZ.ControlledZSymmetricCircuit
public import TNLean.Algebra.QubitBasics

/-!
# Split-index MPS symmetry charge rigidity

This module defines split-index matrix product states (SIMPS) on the ring `Fin N` carrying a
projective virtual representation of the combined `ℤ₂ × ℤ₂` symmetry (`∏ Z` and `∏ CZ`), together
with the pinned-zero and uniform-boundary spanning hypotheses needed to read off virtual operators
from physical traces.

The main theorem `ControlledZGauging.commPhase_eq_of_truncZ_endpoint_action` shows that whenever
two disjointly supported operators `O_L, O_R` realize the truncated string `truncZOp N I` on a
pinned-zero-spanning SIMPS and `O_L` carries a definite `∏ CZ` conjugation charge
`U₂ * O_L = β • (O_L * U₂)`, the scalar `β` is rigidly fixed to the commutator phase
`ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ` of the split-index projective representation.

Source context: Stephen (`arXiv:2404.15883`, Sections 3.4 and 3.4.4) and Franco-Rubio
(`arXiv:2502.20257`, lines 3970–4001).

## Main definitions

* `ControlledZGauging.simpsState`: the periodic state amplitude
  `σ ↦ tr (S^{σ_0, σ_1} ⋯ S^{σ_{N-1}, σ_0})` of a split-index tensor `S`.
* `ControlledZGauging.IsSplitIndexSymmetric`: virtual projective implementation of the combined
  `ℤ₂ × ℤ₂` symmetry (`splitLegPhase`) on a split-index tensor `S`.
* `ControlledZGauging.simpsWordProd`, `ControlledZGauging.simpsWordCZSign`,
  `ControlledZGauging.simpsWordZSign`: matrix product and symmetry signs along an open word with
  fixed boundary bits.
* `ControlledZGauging.IsPinnedZeroSpanning`, `ControlledZGauging.IsUniformBoundarySpanning`:
  finite-length spanning conditions for open split-index words.
* `ControlledZGauging.winUpd`, `ControlledZGauging.siteProd`: a configuration with the labels of one
  window replaced, and the matrix product over an interval of sites.

## Main results

* `ControlledZGauging.simpsWordProd_conj_X`, `ControlledZGauging.simpsWordProd_conj_Z`:
  conjugation of open split-index word products by the virtual symmetry matrices.
* `ControlledZGauging.commPhase_eq_of_truncZ_endpoint_action`: charge rigidity fixing the `∏ CZ`
  charge of any left endpoint operator realizing a truncated `∏ Z` string on a SIMPS.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators ScalarCohomology
open Matrix ManyBody MPOTensor ScalarCohomology Fin.CommRing

namespace ControlledZGauging

/-! ### Split-index states, symmetries, and open word products -/

/-- The periodic state amplitude `σ ↦ tr (S^{σ_0, σ_1} ⋯ S^{σ_{N-1}, σ_0})` of a split-index
tensor `S` on the ring `Fin N`.
Source: `arXiv:2502.20257`, lines 3970–4001; `arXiv:2404.15883`, Section 2, eq. (simps). -/
def simpsState {D : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) (N : ℕ) [NeZero N] :
    (Fin N → Fin 2) → ℂ :=
  fun σ ↦ (List.ofFn fun k : Fin N ↦ S (σ k) (σ (k + 1))).prod.trace

/-- A split-index tensor `S` is symmetric under the combined `ℤ₂ × ℤ₂` symmetry (`∏ Z` and `∏ CZ`)
with projective representation `ρ` when `ρ(g) S^{ab} = χ_g(a, b) S^{ab} ρ(g)` for all `g, a, b`.
Source: `arXiv:2404.15883`, Section 3.4; `arXiv:2502.20257`, line 3970. -/
def IsSplitIndexSymmetric {D : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ)
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (ρ : ProjectiveRepresentation (D := D) ω) : Prop :=
  ∀ (g : Multiplicative (ZMod 2 × ZMod 2)) (a b : Fin 2),
    (ρ.X g : Matrix (Fin D) (Fin D) ℂ) * S a b =
      splitLegPhase g a b • (S a b * (ρ.X g : Matrix (Fin D) (Fin D) ℂ))

/-- Matrix product `S^{a, u_0} S^{u_0, u_1} ⋯ S^{u_{m-1}, b}` along an open word `u` of length `m`
with left boundary bit `a` and right boundary bit `b`. -/
def simpsWordProd {D : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) {m : ℕ}
    (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) : Matrix (Fin D) (Fin D) ℂ :=
  (List.ofFn fun k : Fin (m + 1) ↦
    S (if h : k.val = 0 then a else u ⟨k.val - 1, by omega⟩)
      (if h : k.val < m then u ⟨k.val, h⟩ else b)).prod

/-- Controlled-`Z` sign `∏_{k=0}^m (-1)^{w_k w_{k+1}}` along the open word `(a, u, b)`. -/
def simpsWordCZSign {m : ℕ} (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) : ℂ :=
  ∏ k : Fin (m + 1),
    Fin.bitSign (if h : k.val = 0 then a else u ⟨k.val - 1, by omega⟩)
      (if h : k.val < m then u ⟨k.val, h⟩ else b)

/-- On-site `Z` sign `∏_{k=0}^m (-1)^{w_k}` along `(a, u)`. -/
def simpsWordZSign {m : ℕ} (a : Fin 2) (u : Fin m → Fin 2) : ℂ :=
  ∏ k : Fin (m + 1), zSign (if h : k.val = 0 then a else u ⟨k.val - 1, by omega⟩)

/-- A split-index tensor `S` is **pinned-zero spanning** at length `ℓ` when `S^{00}` is invertible
and the open-word products `{simpsWordProd S 0 u 0 | u : Fin ℓ → Fin 2}` span `Mat_D(ℂ)`. -/
def IsPinnedZeroSpanning {D : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) (ℓ : ℕ) : Prop :=
  IsUnit (S 0 0) ∧
    Submodule.span ℂ (Set.range fun u : Fin ℓ → Fin 2 ↦ simpsWordProd S 0 u 0) = ⊤

/-- A split-index tensor `S` is **uniformly boundary-spanning** at length `ℓ` when `S^{00}` is
invertible and `{simpsWordProd S a u b | u : Fin ℓ → Fin 2}` spans `Mat_D(ℂ)` for every pair of
boundary bits `(a, b)`. Source: `arXiv:2404.15883`, Section 2, Definition 2 (normal SIMPS). -/
def IsUniformBoundarySpanning {D : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ)
    (ℓ : ℕ) : Prop :=
  IsUnit (S 0 0) ∧
    ∀ a b : Fin 2,
      Submodule.span ℂ (Set.range fun u : Fin ℓ → Fin 2 ↦ simpsWordProd S a u b) = ⊤

theorem IsUniformBoundarySpanning.isPinnedZeroSpanning {D : ℕ}
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ} {ℓ : ℕ}
    (h : IsUniformBoundarySpanning S ℓ) : IsPinnedZeroSpanning S ℓ :=
  ⟨h.1, h.2 0 0⟩

lemma simpsWordCZSign_zero (m : ℕ) :
    simpsWordCZSign (m := m) 0 (fun _ ↦ 0) 0 = 1 := by
  refine Finset.prod_eq_one fun k _ ↦ ?_
  split_ifs <;> simp [Fin.bitSign]

lemma simpsWordCZSign_mul_self {m : ℕ} (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) :
    simpsWordCZSign a u b * simpsWordCZSign a u b = 1 := by
  rw [simpsWordCZSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ ↦ czSign_mul_self _ _

lemma simpsWordZSign_zero (m : ℕ) :
    simpsWordZSign (m := m) 0 (fun _ ↦ 0) = 1 := by
  refine Finset.prod_eq_one fun k _ ↦ ?_
  split_ifs <;> simp [zSign]

lemma simpsWordProd_zero {D : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) (m : ℕ) :
    simpsWordProd S (m := m) 0 (fun _ ↦ 0) 0 = (S 0 0) ^ (m + 1) := by
  have hfn : (fun k : Fin (m + 1) ↦
      S (if h : k.val = 0 then 0 else (fun _ : Fin m ↦ (0 : Fin 2)) ⟨k.val - 1, by omega⟩)
        (if h : k.val < m then (fun _ : Fin m ↦ (0 : Fin 2)) ⟨k.val, h⟩ else 0)) =
      fun _ ↦ S 0 0 := by
    funext k; split_ifs <;> rfl
  rw [simpsWordProd, hfn, List.ofFn_const, List.prod_replicate]

theorem list_prod_conj_of_step {D : ℕ} (V : Matrix (Fin D) (Fin D) ℂ)
    {n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (c : Fin n → ℂ)
    (hstep : ∀ k, V * M k = c k • (M k * V)) :
    V * (List.ofFn M).prod = (∏ k, c k) • ((List.ofFn M).prod * V) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ← Matrix.mul_assoc, hstep 0,
      Matrix.smul_mul, Matrix.mul_assoc, ih (fun k ↦ M k.succ) (fun k ↦ c k.succ)
        (fun k ↦ hstep k.succ),
      Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

/-- Conjugating an open split-index word product by the virtual `∏ CZ` matrix extracts the open
controlled-`Z` sign `simpsWordCZSign`. -/
theorem simpsWordProd_conj_X {D : ℕ} {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω} (hS : IsSplitIndexSymmetric S ρ)
    {m : ℕ} (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) :
    (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ) * simpsWordProd S a u b =
      simpsWordCZSign a u b •
        (simpsWordProd S a u b * (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ)) := by
  refine list_prod_conj_of_step _ _ _ fun k ↦ ?_
  simpa only [splitLegPhase, zmod2SqGenCZ, toAdd_ofAdd, ↓reduceIte, one_ne_zero, one_mul] using
    hS zmod2SqGenCZ _ _

/-- Conjugating an open split-index word product by the virtual `∏ Z` matrix extracts the open
on-site `Z` sign `simpsWordZSign`. -/
theorem simpsWordProd_conj_Z {D : ℕ} {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω} (hS : IsSplitIndexSymmetric S ρ)
    {m : ℕ} (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) :
    (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) * simpsWordProd S a u b =
      simpsWordZSign a u •
        (simpsWordProd S a u b * (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ)) := by
  refine list_prod_conj_of_step _ _ _ fun k ↦ ?_
  simpa only [splitLegPhase, zmod2SqGenZ, toAdd_ofAdd, ↓reduceIte, one_ne_zero, mul_one] using
    hS zmod2SqGenZ _ _

/-- In any projective representation of `ℤ₂ × ℤ₂` with factor system `ω`, conjugating the virtual
`∏ Z` matrix by the virtual `∏ CZ` matrix multiplies it by `commPhase ω (0, 1) (1, 0)`. -/
theorem projRep_conj_Z_by_X {D : ℕ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (ρ : ProjectiveRepresentation (D := D) ω) :
    (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ) * (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) *
        (((ρ.X zmod2SqGenCZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
      (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) •
        (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) := by
  have h1 := ρ.map_mul zmod2SqGenCZ zmod2SqGenZ
  have h2 := ρ.map_mul zmod2SqGenZ zmod2SqGenCZ
  rw [mul_comm zmod2SqGenZ zmod2SqGenCZ] at h2
  have hXZ : (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ) *
        (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) =
      (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) •
        ((ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) *
          (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ)) := by
    rw [h1, h2, smul_smul, ScalarCocycle.commPhase, Units.val_mul, Units.val_inv_eq_inv_val,
      mul_assoc, inv_mul_cancel₀ (ω (zmod2SqGenZ, zmod2SqGenCZ)).ne_zero, mul_one]
  rw [hXZ, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv (ρ.X zmod2SqGenCZ), Matrix.mul_one]

/-! ### Products over an interval of sites, and replacement of the labels of a window -/

/-- Adding `1` to `⟨k, _⟩ : Fin N` when `k + 1 < N` does not wrap around. -/
lemma fin_add_one_val_of_lt {N k : ℕ} [NeZero N] (hk : k + 1 < N) :
    ((⟨k, by omega⟩ : Fin N) + 1) = ⟨k + 1, hk⟩ := by
  ext
  rw [Fin.val_add, Fin.val_one']
  have h1 : 1 < N := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hk]

/-- Adding `1` to the last site `⟨N - 1, _⟩ : Fin N` wraps around to `⟨0, _⟩`. -/
lemma fin_last_add_one {N : ℕ} [NeZero N] :
    ((⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) Nat.one_pos⟩ : Fin N) + 1) =
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  ext
  by_cases h1 : N = 1
  · subst h1; simp
  · have h1m : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, Fin.val_one', h1m]
    change (N - 1 + 1) % N = 0
    rw [show N - 1 + 1 = N by omega, Nat.mod_self]

/-- The product of `S` along a stretch of consecutive sites, starting at site `a`, is the open-word
product of the labels in between with the labels at the two ends as boundary bits. -/
private theorem ofFn_prod_eq_simpsWordProd {D N m M a : ℕ} [NeZero N]
    (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) (g : Fin N → Fin 2) (u : Fin m → Fin 2)
    {b₀ b₁ : Fin 2}
    (e : Fin M → Fin N) (he : ∀ i, (e i).val = a + i.val) (hM : M = m + 1)
    (h0 : ∀ k : Fin N, k.val = a → g k = b₀)
    (h1 : ∀ (k : Fin N) (j : Fin m), k.val = a + 1 + j.val → g k = u j)
    (h2 : ∀ k : Fin N, k.val = a + m → g (k + 1) = b₁) :
    (List.ofFn fun i ↦ S (g (e i)) (g (e i + 1))).prod = simpsWordProd S b₀ u b₁ := by
  subst hM
  rw [simpsWordProd]
  refine congrArg (fun F ↦ (List.ofFn F).prod) (funext fun i ↦ ?_)
  have hi := he i
  have hlt := i.isLt
  refine congrArg₂ S ?_ ?_
  · split_ifs with h
    · exact h0 _ (by omega)
    · exact h1 _ _ (by dsimp only; omega)
  · split_ifs with h
    · have hN := (e ⟨i.val + 1, by omega⟩).isLt
      rw [he] at hN
      have hs : e i + 1 = ⟨(e i).val + 1, by dsimp only at hN; omega⟩ :=
        fin_add_one_val_of_lt (k := (e i).val) (by dsimp only at hN; omega)
      rw [hs]
      exact h1 _ _ (by dsimp only; omega)
    · exact h2 _ (by omega)

section Window

variable {N ℓ D : ℕ}

/-- Replace the labels of the sites `s + 1, ..., s + ℓ` by `u`. -/
def winUpd (s : ℕ) (σ : Fin N → Fin 2) (u : Fin ℓ → Fin 2) : Fin N → Fin 2 :=
  fun k ↦ if h : s + 1 ≤ k.val ∧ k.val ≤ s + ℓ then u ⟨k.val - (s + 1), by omega⟩ else σ k

theorem winUpd_of_mem {s : ℕ} {σ : Fin N → Fin 2} {u : Fin ℓ → Fin 2} {k : Fin N} {j : Fin ℓ}
    (h : k.val = s + 1 + j.val) : winUpd s σ u k = u j :=
  (dite_eq_left (by omega)).trans (congrArg u (Fin.ext (by dsimp only; omega)))

theorem winUpd_of_notMem {s : ℕ} {σ : Fin N → Fin 2} {u : Fin ℓ → Fin 2} {k : Fin N}
    (h : ¬ (s + 1 ≤ k.val ∧ k.val ≤ s + ℓ)) : winUpd s σ u k = σ k :=
  dite_eq_right h

/-- A configuration that agrees with `σ` outside the window is the replacement of the window labels
of `σ` by its own. -/
theorem winUpd_eq_of_forall {s : ℕ} (hs : s + ℓ < N) {σ τ : Fin N → Fin 2}
    (h : ∀ k : Fin N, ¬ (s + 1 ≤ k.val ∧ k.val ≤ s + ℓ) → σ k = τ k) :
    winUpd s σ (fun j : Fin ℓ ↦ τ ⟨s + 1 + j.val, by omega⟩) = τ := funext fun k ↦ by
  by_cases hk : s + 1 ≤ k.val ∧ k.val ≤ s + ℓ
  · exact (dite_eq_left hk).trans (congrArg τ (Fin.ext (by dsimp only; omega)))
  · exact (winUpd_of_notMem hk).trans (h k hk)

/-- An operator whose entries vanish between configurations that differ outside the window sums over
the replacements of the window labels. -/
theorem mulVec_eq_sum_winUpd {s : ℕ} (hs : s + ℓ < N)
    {M : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} {σ : Fin N → Fin 2}
    (hM : ∀ τ, M σ τ ≠ 0 → ∀ k : Fin N, ¬ (s + 1 ≤ k.val ∧ k.val ≤ s + ℓ) → σ k = τ k)
    (v : (Fin N → Fin 2) → ℂ) :
    (M *ᵥ v) σ = ∑ u : Fin ℓ → Fin 2, M σ (winUpd s σ u) * v (winUpd s σ u) := by
  refine (Finset.sum_of_injOn (winUpd s σ) (fun u _ u' _ h ↦ funext fun j ↦ ?_)
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) (fun τ _ hτ ↦ ?_) fun u _ ↦ rfl).symm
  · have hj := congrFun h ⟨s + 1 + j.val, by omega⟩
    rwa [winUpd_of_mem (j := j) rfl, winUpd_of_mem (j := j) rfl] at hj
  · by_contra hne
    exact hτ ⟨_, Finset.mem_coe.2 (Finset.mem_univ _),
      winUpd_eq_of_forall hs (hM τ (left_ne_zero_of_mul hne))⟩

/-- An operator supported on the window acts, on a configuration vanishing there, through its
entries on the all-zero background. -/
theorem mulVec_eq_sum_of_mem_supportedOperators {s : ℕ} (hs : s + ℓ < N)
    {M : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hM : M ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) (ringArc N (s + 1) (s + ℓ)))
    {σ : Fin N → Fin 2} (hσ : ∀ k : Fin N, s + 1 ≤ k.val ∧ k.val ≤ s + ℓ → σ k = 0)
    (v : (Fin N → Fin 2) → ℂ) :
    (M *ᵥ v) σ = ∑ u : Fin ℓ → Fin 2, M 0 (winUpd s 0 u) * v (winUpd s σ u) := by
  have hmem (k : Fin N) : k ∈ ringArc N (s + 1) (s + ℓ) ↔ s + 1 ≤ k.val ∧ k.val ≤ s + ℓ := by
    simp [ringArc]
  refine (mulVec_eq_sum_winUpd hs (fun τ h k hk ↦ ?_) v).trans
    (Finset.sum_congr rfl fun u _ ↦ congrArg (· * _) ?_)
  · by_contra hne
    exact h (apply_eq_zero_of_mem_supportedOperators hM (mt (hmem k).1 hk) hne)
  · refine (mem_supportedOperators_iff.1 hM).2 _ _ _ _ (fun k hk ↦ hσ k ((hmem k).1 hk))
      (fun k hk ↦ ?_) (fun k hk ↦ (winUpd_of_notMem (mt (hmem k).2 hk)).symm)
      fun k hk ↦ (winUpd_of_notMem (mt (hmem k).2 hk)).symm
    simp only [winUpd, dite_eq_left ((hmem k).1 hk)]

variable [NeZero N]

/-- The product of the site matrices of a split-index tensor over the sites `i, ..., j - 1`. -/
def siteProd (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) (σ : Fin N → Fin 2)
    (i j : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  (List.ofFn fun k : Fin (j - i) ↦
    S (σ ((i + k.val : ℕ) : Fin N)) (σ (((i + k.val : ℕ) : Fin N) + 1))).prod

theorem siteProd_mul (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) (σ : Fin N → Fin 2)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    siteProd S σ i j * siteProd S σ j k = siteProd S σ i k := by
  rw [siteProd, siteProd, siteProd, ← List.prod_append]
  refine congrArg List.prod (List.ext_getElem (by simp; omega) fun n h _ ↦ ?_)
  simp only [List.getElem_append, List.getElem_ofFn, List.length_ofFn]
  split_ifs with hn
  · rfl
  · rw [show j + (n - (j - i)) = i + n by omega]

theorem simpsState_eq_trace_siteProd (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ)
    (σ : Fin N → Fin 2) : simpsState S N σ = (siteProd S σ 0 N).trace := by
  simp [simpsState, siteProd]

/-- A product over sites outside the window does not see the replacement. -/
theorem siteProd_winUpd {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ} {s i j : ℕ}
    (hs : s + ℓ < N) (h : j ≤ s ∨ s + ℓ + 1 ≤ i ∧ j ≤ N) (σ : Fin N → Fin 2)
    (u : Fin ℓ → Fin 2) : siteProd S (winUpd s σ u) i j = siteProd S σ i j := by
  refine congrArg (fun F ↦ (List.ofFn F).prod) (funext fun k ↦ ?_)
  have hk := k.isLt
  have hv : ((i + k.val : ℕ) : Fin N).val = i + k.val := Fin.val_cast_of_lt (by omega)
  refine congrArg₂ S (winUpd_of_notMem (by omega)) (winUpd_of_notMem ?_)
  rw [← Nat.cast_succ, Fin.val_natCast]
  obtain h' | h' : i + k.val + 1 < N ∨ i + k.val + 1 = N := by omega
  · rw [Nat.mod_eq_of_lt h']; omega
  · rw [Nat.succ_eq_add_one, h', Nat.mod_self]; omega

/-- The product over the window is the open-word product of the new labels. -/
theorem siteProd_winUpd_self (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) {s : ℕ}
    (hs : s + ℓ < N) (σ : Fin N → Fin 2) (u : Fin ℓ → Fin 2) :
    siteProd S (winUpd s σ u) s (s + ℓ + 1) =
      simpsWordProd S (σ (s : ℕ)) u (σ (s + ℓ + 1 : ℕ)) := by
  refine ofFn_prod_eq_simpsWordProd (a := s) S (winUpd s σ u) u
    (fun k : Fin (s + ℓ + 1 - s) ↦ ((s + k.val : ℕ) : Fin N))
    (fun k ↦ Fin.val_cast_of_lt (by omega)) (by omega) (fun k hk ↦ ?_)
    (fun k j hk ↦ winUpd_of_mem hk) fun k hk ↦ ?_
  · exact (winUpd_of_notMem (by omega)).trans
      (congrArg σ (Fin.ext (hk.trans (Fin.val_cast_of_lt (by omega)).symm)))
  · have hk1 : k + 1 = ((s + ℓ + 1 : ℕ) : Fin N) := by
      rw [Nat.cast_succ, ← hk, Fin.cast_val_eq_self]
    rw [hk1]
    refine winUpd_of_notMem ?_
    rw [Fin.val_natCast]
    obtain h' | h' : s + ℓ + 1 < N ∨ s + ℓ + 1 = N := by omega
    · rw [Nat.mod_eq_of_lt h']; omega
    · rw [h', Nat.mod_self]; omega

/-- Moving the virtual `∏ Z` matrix through the sites `i, ..., j` gives the product of their
signs. -/
theorem siteProd_conj_Z {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω} (hS : IsSplitIndexSymmetric S ρ) {i j : ℕ}
    (hj : j < N) (σ : Fin N → Fin 2) :
    (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) * siteProd S σ i (j + 1) =
      (∏ k ∈ ringArc N i j, zSign (σ k)) •
        (siteProd S σ i (j + 1) * (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ)) := by
  refine (list_prod_conj_of_step _ _ (fun k ↦ zSign (σ ((i + k.val : ℕ) : Fin N)))
    fun k ↦ ?_).trans (congrArg (· • _) ?_)
  · simpa only [splitLegPhase, zmod2SqGenZ, toAdd_ofAdd, ↓reduceIte, one_ne_zero, mul_one] using
      hS zmod2SqGenZ _ _
  · have hv (k : Fin (j + 1 - i)) : ((i + k.val : ℕ) : Fin N).val = i + k.val :=
      Fin.val_cast_of_lt (by omega)
    refine Finset.prod_bij (fun k _ ↦ ((i + k.val : ℕ) : Fin N))
      (fun k _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hv]; omega⟩)
      (fun k _ l _ h ↦ Fin.ext (by have := congrArg Fin.val h; rw [hv, hv] at this; omega))
      (fun k hk ↦ ?_) fun _ _ ↦ rfl
    have := (Finset.mem_filter.1 hk).2
    exact ⟨⟨k.val - i, by omega⟩, Finset.mem_univ _, Fin.ext (by rw [hv]; dsimp only; omega)⟩

/-- Replacing the labels of a window changes the `∏ CZ` phase by the ratio of the signs of the two
open words. -/
theorem czPhase_winUpd_mul {s : ℕ} (hs : s + ℓ < N) (σ : Fin N → Fin 2) (u u' : Fin ℓ → Fin 2) :
    czPhase (winUpd s σ u) * czPhase (winUpd s σ u') =
      simpsWordCZSign (σ (s : ℕ)) u (σ (s + ℓ + 1 : ℕ)) *
        simpsWordCZSign (σ (s : ℕ)) u' (σ (s + ℓ + 1 : ℕ)) := by
  -- The phase is the split-index state of the tensor `Fin.bitSign` of bond dimension one.
  let S : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun a b ↦ Fin.bitSign a b • 1
  have hprod {n : ℕ} (f g : Fin n → Fin 2) : (List.ofFn fun k ↦ S (f k) (g k)).prod =
      (∏ k, Fin.bitSign (f k) (g k)) • 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, List.prod_cons, ih, Fin.prod_univ_succ]
      simp [S, smul_smul, mul_comm]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ u : Fin ℓ → Fin 2,
      czPhase (winUpd s σ u) = c * simpsWordCZSign (σ (s : ℕ)) u (σ (s + ℓ + 1 : ℕ)) := by
    refine ⟨(siteProd S σ 0 s * siteProd S σ (s + ℓ + 1) N).trace, fun u ↦ ?_⟩
    have h := simpsState_eq_trace_siteProd S (winUpd s σ u)
    rw [← siteProd_mul S _ (Nat.zero_le s) (by omega : s ≤ N),
      ← siteProd_mul S _ (by omega : s ≤ s + ℓ + 1) (by omega : _ ≤ N),
      siteProd_winUpd hs (.inl le_rfl), siteProd_winUpd hs (.inr ⟨le_rfl, le_rfl⟩),
      siteProd_winUpd_self S hs, simpsWordProd, simpsState, hprod, hprod] at h
    simpa [czPhase, simpsWordCZSign, Matrix.trace_smul, mul_comm] using h
  have hsq : czPhase (winUpd s σ u) * czPhase (winUpd s σ u) = 1 := by
    rw [czPhase, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun _ _ ↦ czSign_mul_self _ _
  have hw := simpsWordCZSign_mul_self (σ (s : ℕ)) u (σ (s + ℓ + 1 : ℕ))
  rw [hc] at hsq
  rw [hc, hc]
  linear_combination
    simpsWordCZSign (σ (s : ℕ)) u (σ (s + ℓ + 1 : ℕ)) *
      simpsWordCZSign (σ (s : ℕ)) u' (σ (s + ℓ + 1 : ℕ)) * (hsq - c ^ 2 * hw)

end Window

/-! ### Charge rigidity for truncated `∏ Z` endpoint operators -/

private theorem trace_quad_eq_of_span {D : ℕ}
    {ι₁ ι₂ : Type*} {M₁ : ι₁ → Matrix (Fin D) (Fin D) ℂ} {M₂ : ι₂ → Matrix (Fin D) (Fin D) ℂ}
    (h1 : Submodule.span ℂ (Set.range M₁) = ⊤) (h2 : Submodule.span ℂ (Set.range M₂) = ⊤)
    {T : Matrix (Fin D) (Fin D) ℂ} (hT : IsUnit T) {A₁ B₁ A₂ B₂ : Matrix (Fin D) (Fin D) ℂ}
    (heq : ∀ x y, (A₁ * M₁ x * B₁ * (M₂ y * T)).trace = (A₂ * M₁ x * B₂ * (M₂ y * T)).trace)
    (i j k l : Fin D) : A₁ i j * B₁ k l = A₂ i j * B₂ k l := by
  let φ (A B Y : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ℂ :=
    Matrix.traceLinearMap (Fin D) ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (B * Y) ∘ₗ LinearMap.mulLeft ℂ A
  let χ (A B X : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ℂ :=
    Matrix.traceLinearMap (Fin D) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (A * X * B) ∘ₗ LinearMap.mulRight ℂ T
  have hX (X : Matrix (Fin D) (Fin D) ℂ) (y : ι₂) :
      (A₁ * X * B₁ * (M₂ y * T)).trace = (A₂ * X * B₂ * (M₂ y * T)).trace := by
    simpa [φ, Matrix.mul_assoc] using LinearMap.congr_fun
      (LinearMap.ext_on_range (f := φ A₁ B₁ (M₂ y * T)) (g := φ A₂ B₂ (M₂ y * T)) h1
        fun x ↦ by simpa [φ, Matrix.mul_assoc] using heq x y) X
  have hY := LinearMap.congr_fun (LinearMap.ext_on_range (f := χ A₁ B₁ (Matrix.single j k 1))
    (g := χ A₂ B₂ (Matrix.single j k 1)) h2 fun y ↦ hX _ y)
    (Matrix.single l i 1 * T⁻¹)
  have hu : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).1 hT)
  have htr (A B : Matrix (Fin D) (Fin D) ℂ) :
      (A * Matrix.single j k (1 : ℂ) * B * Matrix.single l i (1 : ℂ)).trace = A i j * B k l := by
    rw [Matrix.trace_mul_single, Matrix.mul_assoc, Matrix.mul_apply]
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  rw [← htr, ← htr]
  simpa only [χ, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    Matrix.traceLinearMap_apply, Matrix.mul_assoc, hu, Matrix.mul_one] using hY

/-- **Split-index charge rigidity.** Let `S` be a pinned-zero-spanning split-index tensor of
length `ℓ` symmetric under `combinedFamily` with projective representation `ρ` of factor system
`ω`. On a ring of `N ≥ 4 * W + 2 * ℓ + 6` sites, suppose `O_L` and `O_R` are supported on
the disjoint endpoint arcs `ringArc N 1 (2 * W + 1)` and
`ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)` around `L = W + 1` and `R = 3 * W + 4 + ℓ`, satisfy
`(O_L * O_R) *ᵥ simpsState S N = truncZOp N (ringArc N L R) *ᵥ simpsState S N`, and `O_L` has
definite `∏ CZ` conjugation charge `U₂ * O_L = β • (O_L * U₂)`. Then `β` is rigidly equal to
the commutator phase `ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4. -/
theorem commPhase_eq_of_truncZ_endpoint_action {D N W ℓ : ℕ} [NeZero N] (hD : 0 < D)
    (hN : 4 * W + 2 * ℓ + 6 ≤ N)
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω}
    (hS : IsSplitIndexSymmetric S ρ) (hspan : IsPinnedZeroSpanning S ℓ)
    {O_L O_R : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} {β : ℂ}
    (hOL : O_L ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) (ringArc N 1 (2 * W + 1)))
    (hOR : O_R ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)))
    (hcharge : mpo (combinedFamily.tensor zmod2SqGenCZ) N * O_L =
      β • (O_L * mpo (combinedFamily.tensor zmod2SqGenCZ) N))
    (hact : (O_L * O_R) *ᵥ simpsState S N =
      truncZOp N (ringArc N (W + 1) (3 * W + 4 + ℓ)) *ᵥ simpsState S N) :
    β = (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ) := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let P {m : ℕ} (u : Fin m → Fin 2) : Matrix (Fin D) (Fin D) ℂ := simpsWordProd S 0 u 0
  let P₀ : Matrix (Fin D) (Fin D) ℂ := P (m := 2 * W + 1) 0
  -- The configurations carrying words on the two sides of the string and zeros elsewhere.
  let x (v w : Fin ℓ → Fin 2) : Fin N → Fin 2 :=
    winUpd (2 * W + 2) (winUpd (4 * W + 5 + ℓ) 0 w) v
  have hx0 (v w : Fin ℓ → Fin 2) (k : Fin N) (h1 : ¬ (2 * W + 3 ≤ k.val ∧ k.val ≤ 2 * W + 2 + ℓ))
      (h2 : ¬ (4 * W + 6 + ℓ ≤ k.val ∧ k.val ≤ 4 * W + 5 + 2 * ℓ)) : x v w k = 0 :=
    (winUpd_of_notMem h1).trans (winUpd_of_notMem (by omega))
  let T : Matrix (Fin D) (Fin D) ℂ := siteProd S (0 : Fin N → Fin 2) (4 * W + 6 + 2 * ℓ) N
  have hv {n : ℕ} (hn : n < N) : ((n : ℕ) : Fin N).val = n := Fin.val_cast_of_lt hn
  have hmid (v w : Fin ℓ → Fin 2) : siteProd S (x v w) (2 * W + 2) (2 * W + 3 + ℓ) = P v := by
    have h := siteProd_winUpd_self S (by omega : 2 * W + 2 + ℓ < N)
      (winUpd (4 * W + 5 + ℓ) 0 w) v
    rwa [winUpd_of_notMem (by rw [hv (by omega)]; omega),
      winUpd_of_notMem (by rw [hv (by omega)]; omega),
      show 2 * W + 2 + ℓ + 1 = 2 * W + 3 + ℓ by omega] at h
  have hstate (u u' : Fin (2 * W + 1) → Fin 2) (v w : Fin ℓ → Fin 2) :
      simpsState S N (winUpd (2 * W + 3 + ℓ) (winUpd 0 (x v w) u) u') =
        (P u * P v * P u' * (P w * T)).trace := by
    let z := winUpd (2 * W + 3 + ℓ) (winUpd 0 (x v w) u) u'
    have ha : siteProd S z 0 (2 * W + 2) = P u := by
      have h := siteProd_winUpd_self S (s := 0) (ℓ := 2 * W + 1) (by omega) (x v w) u
      rw [hx0 _ _ _ (by rw [hv (by omega)]; omega) (by rw [hv (by omega)]; omega),
        hx0 _ _ _ (by rw [hv (by omega)]; omega) (by rw [hv (by omega)]; omega), Nat.zero_add] at h
      exact (siteProd_winUpd (s := 2 * W + 3 + ℓ) (by omega) (.inl (by omega)) _ _).trans h
    have hb : siteProd S z (2 * W + 2) (2 * W + 3 + ℓ) = P v :=
      ((siteProd_winUpd (by omega) (.inl (by omega)) _ _).trans
        (siteProd_winUpd (by omega) (.inr (by omega)) _ _)).trans (hmid v w)
    have hc : siteProd S z (2 * W + 3 + ℓ) (4 * W + 5 + ℓ) = P u' := by
      have h := siteProd_winUpd_self S (s := 2 * W + 3 + ℓ) (by omega) (winUpd 0 (x v w) u) u'
      rwa [winUpd_of_notMem (by rw [hv (by omega)]; omega),
        winUpd_of_notMem (by rw [hv (by omega)]; omega),
        hx0 _ _ _ (by rw [hv (by omega)]; omega) (by rw [hv (by omega)]; omega),
        hx0 _ _ _ (by rw [hv (by omega)]; omega) (by rw [hv (by omega)]; omega),
        show 2 * W + 3 + ℓ + (2 * W + 1) + 1 = 4 * W + 5 + ℓ by omega] at h
    have hstrip {i j : ℕ} (hi : 4 * W + 5 + ℓ ≤ i) (hj : j ≤ N) :
        siteProd S z i j = siteProd S (winUpd (4 * W + 5 + ℓ) 0 w) i j :=
      ((siteProd_winUpd (by omega) (.inr (by omega)) _ _).trans
        (siteProd_winUpd (by omega) (.inr (by omega)) _ _)).trans
          (siteProd_winUpd (by omega) (.inr (by omega)) _ _)
    have hd : siteProd S z (4 * W + 5 + ℓ) (4 * W + 6 + 2 * ℓ) = P w := by
      rw [hstrip le_rfl (by omega), show 4 * W + 6 + 2 * ℓ = 4 * W + 5 + ℓ + ℓ + 1 by omega]
      exact siteProd_winUpd_self S (by omega) 0 w
    have he : siteProd S z (4 * W + 6 + 2 * ℓ) N = T :=
      (hstrip (by omega) le_rfl).trans (siteProd_winUpd (by omega) (.inr (by omega)) _ _)
    rw [simpsState_eq_trace_siteProd, ← ha, ← hb, ← hc, ← hd, ← he,
      siteProd_mul S z (by omega) (by omega), siteProd_mul S z (by omega) (by omega),
      siteProd_mul S z (by omega) (by omega), siteProd_mul S z (by omega) (by omega)]
  -- The left side of the string relation inserts `Q_L` and `Q_R` on the two sides of the string.
  let Q_L : Matrix (Fin D) (Fin D) ℂ :=
    ∑ u : Fin (2 * W + 1) → Fin 2, O_L 0 (winUpd 0 0 u) • P u
  let Q_R : Matrix (Fin D) (Fin D) ℂ :=
    ∑ u : Fin (2 * W + 1) → Fin 2, O_R 0 (winUpd (2 * W + 3 + ℓ) 0 u) • P u
  have hLHS (v w : Fin ℓ → Fin 2) : ((O_L * O_R) *ᵥ simpsState S N) (x v w) =
      (Q_L * P v * Q_R * (P w * T)).trace := by
    have hR (u : Fin (2 * W + 1) → Fin 2) : (O_R *ᵥ simpsState S N) (winUpd 0 (x v w) u) =
        ∑ u' : Fin (2 * W + 1) → Fin 2,
          O_R 0 (winUpd (2 * W + 3 + ℓ) 0 u') * (P u * P v * P u' * (P w * T)).trace := by
      rw [mulVec_eq_sum_of_mem_supportedOperators (s := 2 * W + 3 + ℓ) (ℓ := 2 * W + 1) (by omega)
        (by rwa [show 2 * W + 3 + ℓ + 1 = 2 * W + 4 + ℓ by omega,
          show 2 * W + 3 + ℓ + (2 * W + 1) = 4 * W + 4 + ℓ by omega]) fun k hk ↦
          (winUpd_of_notMem (by omega)).trans (hx0 v w k (by omega) (by omega))]
      simp only [hstate]
    rw [← Matrix.mulVec_mulVec, mulVec_eq_sum_of_mem_supportedOperators (s := 0)
      (ℓ := 2 * W + 1) (by omega) (by simpa only [Nat.zero_add] using hOL) fun k hk ↦
        hx0 v w k (by omega) (by omega)]
    simp only [hR, Q_L, Q_R, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  -- The right side inserts the virtual `Z` before the string and its inverse after it.
  let Z : Matrix (Fin D) (Fin D) ℂ := (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ)
  let Zinv : Matrix (Fin D) (Fin D) ℂ :=
    (((ρ.X zmod2SqGenZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hZZinv : Z * Zinv = 1 := Units.mul_inv (ρ.X zmod2SqGenZ)
  have hRHS (v w : Fin ℓ → Fin 2) :
      (truncZOp N (ringArc N (W + 1) (3 * W + 4 + ℓ)) *ᵥ simpsState S N) (x v w) =
        (P₀ * Z * P v * (Zinv * P₀) * (P w * T)).trace := by
    have hx : winUpd (2 * W + 3 + ℓ) (winUpd 0 (x v w) (0 : Fin (2 * W + 1) → Fin 2))
        (0 : Fin (2 * W + 1) → Fin 2) = x v w := by
      refine funext fun k ↦ ?_
      by_cases h1 : 2 * W + 3 + ℓ + 1 ≤ k.val ∧ k.val ≤ 2 * W + 3 + ℓ + (2 * W + 1)
      · exact (dite_eq_left h1).trans (hx0 v w k (by omega) (by omega)).symm
      by_cases h2 : 0 + 1 ≤ k.val ∧ k.val ≤ 0 + (2 * W + 1)
      · exact ((winUpd_of_notMem h1).trans (dite_eq_left h2)).trans
          (hx0 v w k (by omega) (by omega)).symm
      · exact (winUpd_of_notMem h1).trans (winUpd_of_notMem h2)
    have hsign : ∏ k ∈ ringArc N (W + 1) (3 * W + 4 + ℓ), zSign (x v w k) =
        ∏ k ∈ ringArc N (2 * W + 2) (2 * W + 2 + ℓ), zSign (x v w k) := by
      refine (Finset.prod_subset (fun k hk ↦ ?_) fun k hk hk' ↦ ?_).symm
      · simp only [ringArc, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
      · simp only [ringArc, Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
        rw [hx0 v w k (by omega) (by omega)]; simp [zSign]
    have hconj := siteProd_conj_Z hS (i := 2 * W + 2) (j := 2 * W + 2 + ℓ) (by omega) (x v w)
    rw [show 2 * W + 2 + ℓ + 1 = 2 * W + 3 + ℓ by omega, hmid, ← hsign] at hconj
    have hpull : Z * P v * Zinv =
        (∏ k ∈ ringArc N (W + 1) (3 * W + 4 + ℓ), zSign (x v w k)) • P v := by
      rw [hconj, Matrix.smul_mul, Matrix.mul_assoc, hZZinv, Matrix.mul_one]
    have hψ := hstate 0 0 v w
    rw [hx] at hψ
    rw [truncZOp, Matrix.mulVec_diagonal, hψ, show P₀ * Z * P v * (Zinv * P₀) =
      P₀ * (Z * P v * Zinv) * P₀ by simp only [Matrix.mul_assoc], hpull]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; rfl
  have hT : IsUnit T := by
    have : T = S 0 0 ^ (N - (4 * W + 6 + 2 * ℓ)) := by simp [T, siteProd]
    rw [this]; exact hspan.1.pow _
  have hentry := trace_quad_eq_of_span hspan.2 hspan.2 hT fun v w ↦
    (hLHS v w).symm.trans ((congrFun hact (x v w)).trans (hRHS v w))
  -- So `Q_L` is a nonzero multiple of `P₀ * Z`.
  have hP₀ : IsUnit P₀ := by
    have : P₀ = S 0 0 ^ (2 * W + 1 + 1) := simpsWordProd_zero S _
    rw [this]; exact hspan.1.pow _
  have hA : P₀ * Z ≠ 0 := (hP₀.mul ⟨ρ.X zmod2SqGenZ, rfl⟩).ne_zero
  have hB : Zinv * P₀ ≠ 0 := (IsUnit.mul ⟨(ρ.X zmod2SqGenZ)⁻¹, rfl⟩ hP₀).ne_zero
  obtain ⟨k, l, hkl⟩ : ∃ k l, (Zinv * P₀) k l ≠ 0 := by
    by_contra! h; exact hB (Matrix.ext h)
  have hprop : Q_R k l • Q_L = (Zinv * P₀) k l • (P₀ * Z) := by
    ext i j
    simpa only [Matrix.smul_apply, smul_eq_mul, mul_comm] using hentry i j k l
  -- Conjugation by the virtual `∏ CZ` matrix multiplies `Q_L` by `β⁻¹` and `P₀ * Z` by the phase.
  let X : Matrix (Fin D) (Fin D) ℂ := (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ)
  let Xinv : Matrix (Fin D) (Fin D) ℂ :=
    (((ρ.X zmod2SqGenCZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hXXinv : X * Xinv = 1 := Units.mul_inv (ρ.X zmod2SqGenCZ)
  have hXP (u : Fin (2 * W + 1) → Fin 2) : X * P u * Xinv = simpsWordCZSign 0 u 0 • P u := by
    rw [simpsWordProd_conj_X hS 0 u 0, Matrix.smul_mul, Matrix.mul_assoc, hXXinv, Matrix.mul_one]
  have hcz (u : Fin (2 * W + 1) → Fin 2) :
      czPhase (winUpd 0 (0 : Fin N → Fin 2) u) = simpsWordCZSign 0 u 0 := by
    have h := czPhase_winUpd_mul (N := N) (s := 0) (by omega) 0 u 0
    have h0 : winUpd 0 (0 : Fin N → Fin 2) (0 : Fin (2 * W + 1) → Fin 2) = 0 := by
      funext k; simp [winUpd]
    have h1 : czPhase (0 : Fin N → Fin 2) = 1 := Finset.prod_eq_one fun _ _ ↦ by simp [Fin.bitSign]
    have h2 : simpsWordCZSign (m := 2 * W + 1) 0 0 0 = 1 := simpsWordCZSign_zero _
    simpa only [h0, h1, h2, Pi.zero_apply, mul_one] using h
  have hQ : β • (X * Q_L * Xinv) = Q_L := by
    simp only [Q_L, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, hXP, smul_smul]
    refine Finset.sum_congr rfl fun u _ ↦ congrArg (· • P u) ?_
    have hU2 : mpo (combinedFamily.tensor zmod2SqGenCZ) N = Matrix.diagonal czPhase := by
      rw [mpo_combinedFamily]
      congr 1; funext σ; exact Finset.prod_congr rfl fun k _ ↦ by simp [splitLegPhase, zmod2SqGenCZ]
    have h := congrFun (congrFun hcharge 0) (winUpd 0 0 u)
    rw [hU2, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul, hcz,
      show czPhase (0 : Fin N → Fin 2) = 1 from
        Finset.prod_eq_one fun _ _ ↦ by simp [Fin.bitSign], one_mul] at h
    exact h.symm
  let c : ℂ := (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ)
  have hPZ : X * (P₀ * Z) * Xinv = c • (P₀ * Z) := by
    have h0 : X * P₀ = P₀ * X := by
      have h := simpsWordProd_conj_X hS 0 (fun _ : Fin (2 * W + 1) ↦ 0) 0
      rw [simpsWordCZSign_zero, one_smul] at h
      exact h
    rw [← Matrix.mul_assoc, h0, Matrix.mul_assoc P₀, Matrix.mul_assoc P₀, projRep_conj_Z_by_X ρ,
      Matrix.mul_smul]
  have hβ : β * c = 1 := by
    refine smul_left_injective ℂ (smul_ne_zero hkl hA) ?_
    change (β * c) • _ = (1 : ℂ) • _
    calc (β * c) • ((Zinv * P₀) k l • (P₀ * Z))
        = β • (X * ((Zinv * P₀) k l • (P₀ * Z)) * Xinv) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, hPZ, mul_smul, smul_comm c]
      _ = (1 : ℂ) • ((Zinv * P₀) k l • (P₀ * Z)) := by
          rw [← hprop, Matrix.mul_smul, Matrix.smul_mul, smul_comm, hQ, one_smul]
  have hswap : c * (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ) = 1 := by
    simp only [c, ScalarCocycle.commPhase, Units.val_mul, Units.val_inv_eq_inv_val]
    have h1 := (ω (zmod2SqGenZ, zmod2SqGenCZ)).ne_zero
    have h2 := (ω (zmod2SqGenCZ, zmod2SqGenZ)).ne_zero
    field_simp
  linear_combination (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ) * hβ - β * hswap

end ControlledZGauging
