/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.ControlledZ.ControlledZSymmetricCircuit
import QICLean.Algebra.Cohomology.CocycleCommPhase

/-!
# Split-index MPS symmetry charge rigidity

This module defines split-index matrix product states (SIMPS) on the ring `Fin N` carrying a
projective virtual representation of the combined `ℤ₂ × ℤ₂` symmetry (`∏ Z` and `∏ CZ`), together
with the uniform boundary spanning condition needed to read off virtual operators from physical
traces.

The main theorem `ControlledZGauging.commPhase_eq_of_truncZ_endpoint_action` shows that whenever
two disjointly supported operators `O_L, O_R` realize the truncated string `truncZOp N I` on a
uniformly boundary-spanning SIMPS and `O_L` carries a definite `∏ CZ` conjugation charge
`U₂ * O_L = β • (O_L * U₂)`, the scalar `β` is rigidly fixed to the commutator phase
`ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ` of the split-index projective representation.

Source context: Stephen (`arXiv:2404.15883`, Sections 3.4 and 3.4.4) and Franco-Rubio
(`arXiv:2502.20257`, lines 3970–4001).

In the source, `S^{ab}` is a `χ^a × χ^b` matrix and the symmetry acts by matrices `V_a` depending on
the physical bit. Both are described here on one space of dimension `D`: projections `P a` of rank
`χ^a` satisfy `P a * S a b = S a b = S a b * P b`, and one representation `ρ` restricts to `V_a` on
the image of `P a`. For the source's tensors take the direct sum of the two bond spaces, its
coordinate projections, and `ρ = V_0 ⊕ V_1`; when `χ^0 = χ^1` and `V_0 = V_1` one can also take
`P a = 1`.

## Main definitions

* `ControlledZGauging.simpsState`: the periodic state amplitude
  `σ ↦ tr (S^{σ_0, σ_1} ⋯ S^{σ_{N-1}, σ_0})` of a split-index tensor `S`.
* `ControlledZGauging.IsSplitIndexSymmetric`: virtual projective implementation of the combined
  `ℤ₂ × ℤ₂` symmetry (`splitLegPhase`) on a split-index tensor `S`.
* `ControlledZGauging.simpsWordProd`, `ControlledZGauging.simpsWordCZSign`,
  `ControlledZGauging.simpsWordZSign`: matrix product and symmetry signs along an open word with
  fixed boundary bits.
* `ControlledZGauging.IsUniformBoundarySpanning`: the open split-index words of one length span the
  matrices of the bond spaces for all boundary bits.
* `ControlledZGauging.winUpd`, `ControlledZGauging.siteProd`: a configuration with the labels of one
  window replaced, and the matrix product over an interval of sites.

## Main results

* `ControlledZGauging.simpsWordProd_conj_X`, `ControlledZGauging.simpsWordProd_conj_Z`:
  conjugation of open split-index word products by the virtual symmetry matrices.
* `ControlledZGauging.IsUniformBoundarySpanning.mono`: spanning at one length implies spanning at
  every larger length.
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
Source: `arXiv:2502.20257`, lines 3970–4001; `arXiv:2404.15883`, Section 3.4. -/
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
    czSign (if h : k.val = 0 then a else u ⟨k.val - 1, by omega⟩)
      (if h : k.val < m then u ⟨k.val, h⟩ else b)

/-- On-site `Z` sign `∏_{k=0}^m (-1)^{w_k}` along `(a, u)`. -/
def simpsWordZSign {m : ℕ} (a : Fin 2) (u : Fin m → Fin 2) : ℂ :=
  ∏ k : Fin (m + 1), zSign (if h : k.val = 0 then a else u ⟨k.val - 1, by omega⟩)

/-- A split-index tensor `S` with bond spaces given by projections `P 0` and `P 1` is **uniformly
boundary-spanning** at length `ℓ` when `{simpsWordProd S a u b | u : Fin ℓ → Fin 2}` spans
`P a * Mat_D(ℂ) * P b` for every pair of boundary bits `(a, b)`. On the images of the projections
this says that the words span all `χ^a × χ^b` matrices, where `χ^a` is the rank of `P a`.
Source: `arXiv:2404.15883`, Definition `def:normalsimps` (normal SIMPS). -/
structure IsUniformBoundarySpanning {D : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ)
    (P : Fin 2 → Matrix (Fin D) (Fin D) ℂ) (ℓ : ℕ) : Prop where
  /-- Each `P a` is a projection. -/
  proj_mul_self : ∀ a, P a * P a = P a
  /-- The two bond spaces are not both zero. -/
  exists_proj_ne_zero : ∃ a, P a ≠ 0
  /-- The rows of `S a b` lie in the bond space of `a`. -/
  proj_mul : ∀ a b, P a * S a b = S a b
  /-- The columns of `S a b` lie in the bond space of `b`. -/
  mul_proj : ∀ a b, S a b * P b = S a b
  /-- The open words from `a` to `b` span all matrices between the two bond spaces. -/
  mem_span : ∀ a b M, P a * M * P b ∈
    Submodule.span ℂ (Set.range fun u : Fin ℓ → Fin 2 ↦ simpsWordProd S a u b)

theorem simpsWordProd_cons {D m : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ)
    (a c : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) :
    simpsWordProd S a (Fin.cons c u : Fin (m + 1) → Fin 2) b = S a c * simpsWordProd S c u b := by
  rw [simpsWordProd, List.ofFn_succ, List.prod_cons]
  refine congrArg₂ (· * ·) rfl (congrArg (fun F ↦ (List.ofFn F).prod) (funext fun k ↦ ?_))
  refine congrArg₂ S ?_ ?_
  · cases k using Fin.cases <;> rfl
  · simp only [Fin.val_succ, Nat.add_lt_add_iff_right]
    rfl

namespace IsUniformBoundarySpanning

variable {D ℓ m : ℕ} {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ}
  {P : Fin 2 → Matrix (Fin D) (Fin D) ℂ}

theorem simpsWordProd_mul_proj (h : IsUniformBoundarySpanning S P ℓ) (a : Fin 2)
    (u : Fin m → Fin 2) (b : Fin 2) : simpsWordProd S a u b * P b = simpsWordProd S a u b := by
  induction m generalizing a with
  | zero => simpa [simpsWordProd] using h.mul_proj a b
  | succ m ih => rw [← Fin.cons_self_tail u, simpsWordProd_cons, Matrix.mul_assoc, ih]

theorem proj_mul_simpsWordProd (h : IsUniformBoundarySpanning S P ℓ) (a : Fin 2)
    (u : Fin m → Fin 2) (b : Fin 2) : P a * simpsWordProd S a u b = simpsWordProd S a u b := by
  cases m with
  | zero => simpa [simpsWordProd] using h.proj_mul a b
  | succ m => rw [← Fin.cons_self_tail u, simpsWordProd_cons, ← Matrix.mul_assoc, h.proj_mul]

/-- Spanning at one length implies spanning at every larger length.
Source: `arXiv:2404.15883`, the paragraph after Definition `def:normalsimps`. -/
theorem mono (h : IsUniformBoundarySpanning S P ℓ) (hm : ℓ ≤ m) :
    IsUniformBoundarySpanning S P m := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    refine { h with mem_span := fun a b M ↦ ?_ }
    refine Submodule.span_le.2 ?_ (ih.mem_span a b M)
    rintro _ ⟨u, rfl⟩
    -- Every word starts with some `S a c`, and `S a c * Y` is a combination of longer words.
    obtain ⟨c, Y, hY⟩ : ∃ c Y, simpsWordProd S a u b = S a c * (P c * Y * P b) := by
      cases m with
      | zero =>
        refine ⟨b, 1, ?_⟩
        rw [Matrix.mul_one, h.proj_mul_self, h.mul_proj]
        simp [simpsWordProd]
      | succ m =>
        refine ⟨u 0, simpsWordProd S (u 0) (Fin.tail u) b, ?_⟩
        rw [h.proj_mul_simpsWordProd, h.simpsWordProd_mul_proj, ← simpsWordProd_cons,
          Fin.cons_self_tail]
    have hle : Submodule.span ℂ (Set.range fun v : Fin m → Fin 2 ↦ simpsWordProd S c v b) ≤
        (Submodule.span ℂ (Set.range fun v : Fin (m + 1) → Fin 2 ↦ simpsWordProd S a v b)).comap
          (LinearMap.mulLeft ℂ (S a c)) := by
      rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span ⟨Fin.cons c v, simpsWordProd_cons S a c v b⟩
    change simpsWordProd S a u b ∈ _
    exact hY ▸ hle (ih.mem_span c b Y)

/-- A uniformly boundary-spanning tensor has nonzero open words of every length, since a nonzero
long word contains nonzero words of all smaller lengths. -/
theorem exists_simpsWordProd_ne_zero (h : IsUniformBoundarySpanning S P ℓ) (m : ℕ) :
    ∃ (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2), simpsWordProd S a u b ≠ 0 := by
  by_contra! h0
  have hall : ∀ n, m ≤ n → ∀ a (u : Fin n → Fin 2) b, simpsWordProd S a u b = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h0
    | succ n _ ih =>
      intro a u b
      rw [← Fin.cons_self_tail u, simpsWordProd_cons, ih, Matrix.mul_zero]
  obtain ⟨a, ha⟩ := h.exists_proj_ne_zero
  have hmem := (h.mono (le_max_left ℓ m)).mem_span a a 1
  simp only [hall _ (le_max_right ℓ m), Set.range_const, Submodule.span_zero_singleton,
    Submodule.mem_bot, Matrix.mul_one, h.proj_mul_self] at hmem
  exact ha hmem

end IsUniformBoundarySpanning

lemma simpsWordCZSign_mul_self {m : ℕ} (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) :
    simpsWordCZSign a u b * simpsWordCZSign a u b = 1 := by
  rw [simpsWordCZSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ ↦ czSign_mul_self _ _

lemma simpsWordZSign_ne_zero {m : ℕ} (a : Fin 2) (u : Fin m → Fin 2) :
    simpsWordZSign a u ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ ↦ by
    generalize (if h : k.val = 0 then a else u ⟨k.val - 1, by omega⟩) = c
    fin_cases c <;> simp [zSign]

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

/-- The virtual `∏ Z` matrix, multiplied to the right of an open word, preserves the bond space of
its right end. -/
theorem IsUniformBoundarySpanning.simpsWordProd_mul_Z_mul_proj {D ℓ m : ℕ}
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ} {P : Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω} (h : IsUniformBoundarySpanning S P ℓ)
    (hS : IsSplitIndexSymmetric S ρ) (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) :
    simpsWordProd S a u b * (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) * P b =
      simpsWordProd S a u b * (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) := by
  refine smul_right_injective _ (simpsWordZSign_ne_zero a u) ?_
  change _ • (_ * _) = _ • (_ * _)
  rw [← Matrix.smul_mul, ← simpsWordProd_conj_Z hS, Matrix.mul_assoc, h.simpsWordProd_mul_proj]

/-- The inverse of the virtual `∏ Z` matrix, multiplied to the left of an open word, preserves the
bond space of its left end. -/
theorem IsUniformBoundarySpanning.proj_mul_Z_inv_mul_simpsWordProd {D ℓ m : ℕ}
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ} {P : Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω} (h : IsUniformBoundarySpanning S P ℓ)
    (hS : IsSplitIndexSymmetric S ρ) (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) :
    P a * ((((ρ.X zmod2SqGenZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
        simpsWordProd S a u b) =
      (((ρ.X zmod2SqGenZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
        simpsWordProd S a u b := by
  have hw : (((ρ.X zmod2SqGenZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
      simpsWordProd S a u b = (simpsWordZSign a u)⁻¹ • (simpsWordProd S a u b *
        (((ρ.X zmod2SqGenZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
    have hinv : (((ρ.X zmod2SqGenZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
        (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) = 1 := Units.inv_mul _
    have hinv' : (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) *
        (((ρ.X zmod2SqGenZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) = 1 := Units.mul_inv _
    have h1 := congrArg (fun M ↦ (((ρ.X zmod2SqGenZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
      M * (((ρ.X zmod2SqGenZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))
      (simpsWordProd_conj_Z hS a u b)
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hinv', Matrix.mul_one] at h1
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul] at h1
    rw [h1, inv_smul_smul₀ (simpsWordZSign_ne_zero a u)]
  rw [hw, Matrix.mul_smul, ← Matrix.mul_assoc, h.proj_mul_simpsWordProd]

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
  rw [zmod2Sq_mul_comm zmod2SqGenZ zmod2SqGenCZ] at h2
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

/-- An operator supported on the window acts, on a configuration that agrees with `η` there, through
its entries on the background `η`. -/
theorem mulVec_eq_sum_of_mem_supportedOperators {s : ℕ} (hs : s + ℓ < N)
    {M : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hM : M ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) (ringArc N (s + 1) (s + ℓ)))
    {σ η : Fin N → Fin 2} (hσ : ∀ k : Fin N, s + 1 ≤ k.val ∧ k.val ≤ s + ℓ → σ k = η k)
    (v : (Fin N → Fin 2) → ℂ) :
    (M *ᵥ v) σ = ∑ u : Fin ℓ → Fin 2, M η (winUpd s η u) * v (winUpd s σ u) := by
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

lemma czPhase_mul_self (σ : Fin N → Fin 2) : czPhase σ * czPhase σ = 1 := by
  rw [czPhase, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ ↦ czSign_mul_self _ _

/-- Replacing the labels of a window changes the `∏ CZ` phase by the ratio of the signs of the two
open words. -/
theorem czPhase_winUpd_mul {s : ℕ} (hs : s + ℓ < N) (σ : Fin N → Fin 2) (u u' : Fin ℓ → Fin 2) :
    czPhase (winUpd s σ u) * czPhase (winUpd s σ u') =
      simpsWordCZSign (σ (s : ℕ)) u (σ (s + ℓ + 1 : ℕ)) *
        simpsWordCZSign (σ (s : ℕ)) u' (σ (s + ℓ + 1 : ℕ)) := by
  -- The phase is the split-index state of the tensor `czSign` of bond dimension one.
  let S : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun a b ↦ czSign a b • 1
  have hprod {n : ℕ} (f g : Fin n → Fin 2) : (List.ofFn fun k ↦ S (f k) (g k)).prod =
      (∏ k, czSign (f k) (g k)) • 1 := by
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
  have hsq := czPhase_mul_self (winUpd s σ u)
  have hw := simpsWordCZSign_mul_self (σ (s : ℕ)) u (σ (s + ℓ + 1 : ℕ))
  rw [hc] at hsq
  rw [hc, hc]
  linear_combination
    simpsWordCZSign (σ (s : ℕ)) u (σ (s + ℓ + 1 : ℕ)) *
      simpsWordCZSign (σ (s : ℕ)) u' (σ (s + ℓ + 1 : ℕ)) * (hsq - c ^ 2 * hw)

end Window

/-! ### Charge rigidity for truncated `∏ Z` endpoint operators -/

private theorem trace_quad_eq_of_span {D : ℕ} {ι₁ ι₂ : Type*}
    {M₁ : ι₁ → Matrix (Fin D) (Fin D) ℂ} {M₂ : ι₂ → Matrix (Fin D) (Fin D) ℂ}
    {P Q : Matrix (Fin D) (Fin D) ℂ}
    (h1 : ∀ M, Q * M * P ∈ Submodule.span ℂ (Set.range M₁))
    (h2 : ∀ M, Q * M * P ∈ Submodule.span ℂ (Set.range M₂))
    {A₁ B₁ A₂ B₂ : Matrix (Fin D) (Fin D) ℂ}
    (hA₁ : P * A₁ * Q = A₁) (hB₁ : P * B₁ * Q = B₁) (hA₂ : P * A₂ * Q = A₂) (hB₂ : P * B₂ * Q = B₂)
    (heq : ∀ x y, (A₁ * M₁ x * B₁ * M₂ y).trace = (A₂ * M₁ x * B₂ * M₂ y).trace)
    (i j k l : Fin D) : A₁ i j * B₁ k l = A₂ i j * B₂ k l := by
  have hspan (X Y : Matrix (Fin D) (Fin D) ℂ) (hX : X ∈ Submodule.span ℂ (Set.range M₁))
      (hY : Y ∈ Submodule.span ℂ (Set.range M₂)) :
      (A₁ * X * B₁ * Y).trace = (A₂ * X * B₂ * Y).trace := by
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨x, rfl⟩ := hX
      induction hY using Submodule.span_induction with
      | mem Y hY => obtain ⟨y, rfl⟩ := hY; exact heq x y
      | zero => simp
      | add Y Y' _ _ h h' => simp only [Matrix.mul_add, Matrix.trace_add, h, h']
      | smul c Y _ h => simp only [Matrix.mul_smul, Matrix.trace_smul, h]
    | zero => simp
    | add X X' _ _ h h' => simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, h, h']
    | smul c X _ h => simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, h]
  -- The projections can be moved from `A` and `B` onto the matrices between them.
  have hall (A B X Y : Matrix (Fin D) (Fin D) ℂ) (hA : P * A * Q = A) (hB : P * B * Q = B) :
      (A * (Q * X * P) * B * (Q * Y * P)).trace = (A * X * B * Y).trace := by
    conv_rhs => rw [← hA, ← hB, Matrix.mul_assoc P A Q, Matrix.mul_assoc P, Matrix.mul_assoc P,
      Matrix.mul_assoc P, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have htr (A B : Matrix (Fin D) (Fin D) ℂ) :
      (A * Matrix.single j k (1 : ℂ) * B * Matrix.single l i (1 : ℂ)).trace = A i j * B k l := by
    rw [Matrix.trace_mul_single, Matrix.mul_assoc, Matrix.mul_apply]
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  rw [← htr, ← htr, ← hall _ _ _ _ hA₁ hB₁, ← hall _ _ _ _ hA₂ hB₂]
  exact hspan _ _ (h1 _) (h2 _)

/-- **Split-index charge rigidity.** Let `S` be a split-index tensor, uniformly boundary-spanning at
length `ℓ` and symmetric under `combinedFamily` with projective representation `ρ` of factor
system `ω`. On a ring of `N ≥ 4 * W + 2 * ℓ + 6` sites, suppose `O_L` and `O_R` are supported on
the disjoint endpoint arcs `ringArc N 1 (2 * W + 1)` and
`ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)` around `L = W + 1` and `R = 3 * W + 4 + ℓ`, satisfy
`(O_L * O_R) *ᵥ simpsState S N = truncZOp N (ringArc N L R) *ᵥ simpsState S N`, and `O_L` has
definite `∏ CZ` conjugation charge `U₂ * O_L = β • (O_L * U₂)`. Then `β` is rigidly equal to
the commutator phase `ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4. -/
theorem commPhase_eq_of_truncZ_endpoint_action {D N W ℓ : ℕ} [NeZero N]
    (hN : 4 * W + 2 * ℓ + 6 ≤ N)
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ} {E : Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω}
    (hS : IsSplitIndexSymmetric S ρ) (hspan : IsUniformBoundarySpanning S E ℓ)
    {O_L O_R : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} {β : ℂ}
    (hOL : O_L ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) (ringArc N 1 (2 * W + 1)))
    (hOR : O_R ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)))
    (hcharge : mpo (combinedFamily.tensor zmod2SqGenCZ) N * O_L =
      β • (O_L * mpo (combinedFamily.tensor zmod2SqGenCZ) N))
    (hact : (O_L * O_R) *ᵥ simpsState S N =
      truncZOp N (ringArc N (W + 1) (3 * W + 4 + ℓ)) *ᵥ simpsState S N) :
    β = (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ) := by
  -- A nonzero word `(a, w, b)`, pinned on the two arcs and their boundary sites.
  obtain ⟨a, w, b, hw⟩ := hspan.exists_simpsWordProd_ne_zero (2 * W + 1)
  let P (u : Fin (2 * W + 1) → Fin 2) : Matrix (Fin D) (Fin D) ℂ := simpsWordProd S a u b
  let M {m : ℕ} (v : Fin m → Fin 2) : Matrix (Fin D) (Fin D) ℂ := simpsWordProd S b v a
  let ζ : Fin N → Fin 2 := fun k ↦ if k.val = 0 ∨ k.val = 2 * W + 3 + ℓ then a else b
  let η : Fin N → Fin 2 := winUpd (2 * W + 3 + ℓ) (winUpd 0 ζ w) w
  have hv {n : ℕ} (hn : n < N) : ((n : ℕ) : Fin N).val = n := Fin.val_cast_of_lt hn
  have hηa {k : Fin N} (hk : k.val = 0 ∨ k.val = 2 * W + 3 + ℓ) : η k = a :=
    ((winUpd_of_notMem (by omega)).trans (winUpd_of_notMem (by omega))).trans (ite_eq_left hk)
  have hηb {k : Fin N} (hk : k.val = 2 * W + 2 ∨ k.val = 4 * W + 5 + ℓ) : η k = b :=
    ((winUpd_of_notMem (by omega)).trans (winUpd_of_notMem (by omega))).trans
      (ite_eq_right (by omega))
  -- The second window reaches the end of the ring.
  obtain ⟨t, ht, hNt⟩ : ∃ t, ℓ ≤ t ∧ N = 4 * W + 5 + ℓ + t + 1 :=
    ⟨N - (4 * W + 6 + ℓ), by omega, by omega⟩
  -- The configurations carrying words on the two sides of the string and `η` elsewhere.
  let x (v : Fin ℓ → Fin 2) (y : Fin t → Fin 2) : Fin N → Fin 2 :=
    winUpd (2 * W + 2) (winUpd (4 * W + 5 + ℓ) η y) v
  have hxη (v : Fin ℓ → Fin 2) (y : Fin t → Fin 2) (k : Fin N)
      (h1 : ¬ (2 * W + 3 ≤ k.val ∧ k.val ≤ 2 * W + 2 + ℓ)) (h2 : k.val ≤ 4 * W + 5 + ℓ) :
      x v y k = η k :=
    (winUpd_of_notMem h1).trans (winUpd_of_notMem (by omega))
  have hmid (v : Fin ℓ → Fin 2) (y : Fin t → Fin 2) :
      siteProd S (x v y) (2 * W + 2) (2 * W + 3 + ℓ) = M v := by
    have h := siteProd_winUpd_self S (by omega : 2 * W + 2 + ℓ < N) (winUpd (4 * W + 5 + ℓ) η y) v
    rwa [winUpd_of_notMem (by rw [hv (by omega)]; omega),
      winUpd_of_notMem (by rw [hv (by omega)]; omega), hηb (by rw [hv (by omega)]; omega),
      hηa (by rw [hv (by omega)]; omega),
      show 2 * W + 2 + ℓ + 1 = 2 * W + 3 + ℓ by omega] at h
  have hstate (u u' : Fin (2 * W + 1) → Fin 2) (v : Fin ℓ → Fin 2) (y : Fin t → Fin 2) :
      simpsState S N (winUpd (2 * W + 3 + ℓ) (winUpd 0 (x v y) u) u') =
        (P u * M v * P u' * M y).trace := by
    let z := winUpd (2 * W + 3 + ℓ) (winUpd 0 (x v y) u) u'
    have ha : siteProd S z 0 (2 * W + 2) = P u := by
      have h := siteProd_winUpd_self S (s := 0) (ℓ := 2 * W + 1) (by omega) (x v y) u
      rw [hxη _ _ _ (by rw [hv (by omega)]; omega) (by rw [hv (by omega)]; omega),
        hxη _ _ _ (by rw [hv (by omega)]; omega) (by rw [hv (by omega)]; omega),
        hηa (by rw [hv (by omega)]; omega), hηb (by rw [hv (by omega)]; omega), Nat.zero_add] at h
      exact (siteProd_winUpd (s := 2 * W + 3 + ℓ) (by omega) (.inl (by omega)) _ _).trans h
    have hb : siteProd S z (2 * W + 2) (2 * W + 3 + ℓ) = M v :=
      ((siteProd_winUpd (by omega) (.inl (by omega)) _ _).trans
        (siteProd_winUpd (by omega) (.inr (by omega)) _ _)).trans (hmid v y)
    have hc : siteProd S z (2 * W + 3 + ℓ) (4 * W + 5 + ℓ) = P u' := by
      have h := siteProd_winUpd_self S (s := 2 * W + 3 + ℓ) (by omega) (winUpd 0 (x v y) u) u'
      rwa [winUpd_of_notMem (by rw [hv (by omega)]; omega),
        winUpd_of_notMem (by rw [hv (by omega)]; omega),
        hxη _ _ _ (by rw [hv (by omega)]; omega) (by rw [hv (by omega)]; omega),
        hxη _ _ _ (by rw [hv (by omega)]; omega) (by rw [hv (by omega)]; omega),
        hηa (by rw [hv (by omega)]; omega), hηb (by rw [hv (by omega)]; omega),
        show 2 * W + 3 + ℓ + (2 * W + 1) + 1 = 4 * W + 5 + ℓ by omega] at h
    have hd : siteProd S z (4 * W + 5 + ℓ) N = M y := by
      have h := siteProd_winUpd_self S (s := 4 * W + 5 + ℓ) (by omega) η y
      rw [hηb (by rw [hv (by omega)]; omega), ← hNt, hηa (by simp)] at h
      exact (((siteProd_winUpd (by omega) (.inr (by omega)) _ _).trans
        (siteProd_winUpd (by omega) (.inr (by omega)) _ _)).trans
          (siteProd_winUpd (by omega) (.inr (by omega)) _ _)).trans h
    rw [simpsState_eq_trace_siteProd, ← ha, ← hb, ← hc, ← hd,
      siteProd_mul S z (by omega) (by omega), siteProd_mul S z (by omega) (by omega),
      siteProd_mul S z (by omega) (by omega)]
  -- The left side of the string relation inserts `Q_L` and `Q_R` on the two sides of the string.
  let Q_L : Matrix (Fin D) (Fin D) ℂ :=
    ∑ u : Fin (2 * W + 1) → Fin 2, O_L η (winUpd 0 η u) • P u
  let Q_R : Matrix (Fin D) (Fin D) ℂ :=
    ∑ u : Fin (2 * W + 1) → Fin 2, O_R η (winUpd (2 * W + 3 + ℓ) η u) • P u
  have hLHS (v : Fin ℓ → Fin 2) (y : Fin t → Fin 2) :
      ((O_L * O_R) *ᵥ simpsState S N) (x v y) = (Q_L * M v * Q_R * M y).trace := by
    have hR (u : Fin (2 * W + 1) → Fin 2) : (O_R *ᵥ simpsState S N) (winUpd 0 (x v y) u) =
        ∑ u' : Fin (2 * W + 1) → Fin 2,
          O_R η (winUpd (2 * W + 3 + ℓ) η u') * (P u * M v * P u' * M y).trace := by
      rw [mulVec_eq_sum_of_mem_supportedOperators (s := 2 * W + 3 + ℓ) (ℓ := 2 * W + 1) (by omega)
        (by rwa [show 2 * W + 3 + ℓ + 1 = 2 * W + 4 + ℓ by omega,
          show 2 * W + 3 + ℓ + (2 * W + 1) = 4 * W + 4 + ℓ by omega]) fun k hk ↦
          (winUpd_of_notMem (by omega)).trans (hxη v y k (by omega) (by omega))]
      simp only [hstate]
    rw [← Matrix.mulVec_mulVec, mulVec_eq_sum_of_mem_supportedOperators (s := 0)
      (ℓ := 2 * W + 1) (by omega) (by simpa only [Nat.zero_add] using hOL) fun k hk ↦
        hxη v y k (by omega) (by omega)]
    simp only [hR, Q_L, Q_R, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  -- The right side inserts the virtual `Z` before the string and its inverse after it, up to the
  -- sign `ε` of the pinned labels under the string.
  let Z : Matrix (Fin D) (Fin D) ℂ := (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ)
  let Zinv : Matrix (Fin D) (Fin D) ℂ :=
    (((ρ.X zmod2SqGenZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hZZinv : Z * Zinv = 1 := Units.mul_inv (ρ.X zmod2SqGenZ)
  have hmidArc : ringArc N (2 * W + 2) (2 * W + 2 + ℓ) ⊆
      ringArc N (W + 1) (3 * W + 4 + ℓ) := fun k hk ↦ by
    simp only [ringArc, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
  let ε : ℂ := ∏ k ∈ ringArc N (W + 1) (3 * W + 4 + ℓ) \ ringArc N (2 * W + 2) (2 * W + 2 + ℓ),
    zSign (η k)
  have hε : ε ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ ↦ by
    generalize η k = c; fin_cases c <;> simp [zSign]
  have hRHS (v : Fin ℓ → Fin 2) (y : Fin t → Fin 2) :
      (truncZOp N (ringArc N (W + 1) (3 * W + 4 + ℓ)) *ᵥ simpsState S N) (x v y) =
        (ε • (P w * Z) * M v * (Zinv * P w) * M y).trace := by
    have hx : winUpd (2 * W + 3 + ℓ) (winUpd 0 (x v y) w) w = x v y := by
      refine funext fun k ↦ ?_
      by_cases h1 : 2 * W + 3 + ℓ + 1 ≤ k.val ∧ k.val ≤ 2 * W + 3 + ℓ + (2 * W + 1)
      · refine Eq.trans ?_ (hxη v y k (by omega) (by omega)).symm
        exact (dite_eq_left h1).trans (show η k = _ from dite_eq_left h1).symm
      rw [winUpd_of_notMem h1]
      by_cases h2 : 0 + 1 ≤ k.val ∧ k.val ≤ 0 + (2 * W + 1)
      · refine Eq.trans ?_ (hxη v y k (by omega) (by omega)).symm
        exact (dite_eq_left h2).trans ((winUpd_of_notMem h1).trans (dite_eq_left h2)).symm
      · exact winUpd_of_notMem h2
    have hsign : ∏ k ∈ ringArc N (W + 1) (3 * W + 4 + ℓ), zSign (x v y k) =
        ε * ∏ k ∈ ringArc N (2 * W + 2) (2 * W + 2 + ℓ), zSign (x v y k) := by
      rw [← Finset.prod_sdiff hmidArc]
      refine congrArg (· * _) (Finset.prod_congr rfl fun k hk ↦ ?_)
      simp only [ringArc, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [hxη v y k (by omega) (by omega)]
    have hconj := siteProd_conj_Z hS (i := 2 * W + 2) (j := 2 * W + 2 + ℓ) (by omega) (x v y)
    rw [show 2 * W + 2 + ℓ + 1 = 2 * W + 3 + ℓ by omega, hmid] at hconj
    have hpull : Z * M v * Zinv =
        (∏ k ∈ ringArc N (2 * W + 2) (2 * W + 2 + ℓ), zSign (x v y k)) • M v := by
      rw [hconj, Matrix.smul_mul, Matrix.mul_assoc, hZZinv, Matrix.mul_one]
    have hψ := hstate w w v y
    rw [hx] at hψ
    rw [truncZOp, Matrix.mulVec_diagonal, hψ, hsign, show ε • (P w * Z) * M v * (Zinv * P w) =
      ε • (P w * (Z * M v * Zinv) * P w) by simp only [Matrix.mul_assoc, Matrix.smul_mul], hpull]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
  have hP (u : Fin (2 * W + 1) → Fin 2) : E a * P u * E b = P u := by
    rw [hspan.proj_mul_simpsWordProd, hspan.simpsWordProd_mul_proj]
  have hentry := trace_quad_eq_of_span (P := E a) (Q := E b) (hspan.mem_span b a)
      ((hspan.mono ht).mem_span b a)
      (by simp only [Q_L, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hP])
      (by simp only [Q_R, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hP])
      (by rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hspan.proj_mul_simpsWordProd,
        hspan.simpsWordProd_mul_Z_mul_proj hS])
      (by rw [hspan.proj_mul_Z_inv_mul_simpsWordProd hS, Matrix.mul_assoc,
        hspan.simpsWordProd_mul_proj]) fun v y ↦
    (hLHS v y).symm.trans ((congrFun hact (x v y)).trans (hRHS v y))
  -- So `Q_L` is a nonzero multiple of `P w * Z`.
  have hA : ε • (P w * Z) ≠ 0 :=
    smul_ne_zero hε ((ρ.X zmod2SqGenZ).isUnit.mul_left_eq_zero.not.2 hw)
  have hB : Zinv * P w ≠ 0 := (ρ.X zmod2SqGenZ)⁻¹.isUnit.mul_right_eq_zero.not.2 hw
  obtain ⟨k, l, hkl⟩ : ∃ k l, (Zinv * P w) k l ≠ 0 := by
    by_contra! h; exact hB (Matrix.ext h)
  have hprop : Q_R k l • Q_L = (Zinv * P w) k l • ε • (P w * Z) := by
    ext i j
    simpa only [Matrix.smul_apply, smul_eq_mul, mul_comm] using hentry i j k l
  -- Conjugation by the virtual `∏ CZ` matrix multiplies `Q_L` by `β⁻¹` and `P w * Z` by the phase,
  -- both up to the sign of the word `(a, w, b)`.
  let X : Matrix (Fin D) (Fin D) ℂ := (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ)
  let Xinv : Matrix (Fin D) (Fin D) ℂ :=
    (((ρ.X zmod2SqGenCZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hXXinv : X * Xinv = 1 := Units.mul_inv (ρ.X zmod2SqGenCZ)
  let χ (u : Fin (2 * W + 1) → Fin 2) : ℂ := simpsWordCZSign a u b
  have hχ (u : Fin (2 * W + 1) → Fin 2) : χ u * χ u = 1 := simpsWordCZSign_mul_self a u b
  have hXP (u : Fin (2 * W + 1) → Fin 2) : X * P u * Xinv = χ u • P u := by
    rw [simpsWordProd_conj_X hS a u b, Matrix.smul_mul, Matrix.mul_assoc, hXXinv, Matrix.mul_one]
  have hcz (u : Fin (2 * W + 1) → Fin 2) :
      czPhase η * czPhase (winUpd 0 η u) = χ w * χ u := by
    have hη : winUpd 0 η w = η := funext fun k ↦ by
      by_cases h2 : 0 + 1 ≤ k.val ∧ k.val ≤ 0 + (2 * W + 1)
      · exact (dite_eq_left h2).trans
          ((winUpd_of_notMem (by omega)).trans (dite_eq_left h2)).symm
      · exact winUpd_of_notMem h2
    have h := czPhase_winUpd_mul (N := N) (s := 0) (by omega) η w u
    rwa [hη, hηa (by simp), hηb (by rw [hv (by omega)]; omega)] at h
  have hQ : β • (X * Q_L * Xinv) = χ w • Q_L := by
    simp only [Q_L, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, hXP, smul_smul]
    refine Finset.sum_congr rfl fun u _ ↦ congrArg (· • P u) ?_
    have hU2 : mpo (combinedFamily.tensor zmod2SqGenCZ) N = Matrix.diagonal czPhase := by
      rw [mpo_combinedFamily]
      congr 1; funext σ; exact Finset.prod_congr rfl fun k _ ↦ by simp [splitLegPhase, zmod2SqGenCZ]
    have h := congrFun (congrFun hcharge η) (winUpd 0 η u)
    rw [hU2, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul] at h
    linear_combination -(χ u * czPhase (winUpd 0 η u)) * h +
      O_L η (winUpd 0 η u) * χ u * hcz u -
      β * O_L η (winUpd 0 η u) * χ u * czPhase_mul_self (winUpd 0 η u) +
      O_L η (winUpd 0 η u) * χ w * hχ u
  let c : ℂ := (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ)
  have hPZ : X * (P w * Z) * Xinv = (χ w * c) • (P w * Z) := by
    rw [← Matrix.mul_assoc, simpsWordProd_conj_X hS a w b, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc (simpsWordProd S a w b), Matrix.mul_assoc (simpsWordProd S a w b),
      projRep_conj_Z_by_X ρ, Matrix.mul_smul, smul_smul]
  have hβ : β * c = 1 := by
    have hβχ : β * (χ w * c) = χ w := by
      refine smul_left_injective ℂ (smul_ne_zero hkl hA) ?_
      calc (β * (χ w * c)) • ((Zinv * P w) k l • ε • (P w * Z))
          = β • (X * ((Zinv * P w) k l • ε • (P w * Z)) * Xinv) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, hPZ, smul_smul]; congr 1; ring
        _ = χ w • ((Zinv * P w) k l • ε • (P w * Z)) := by
            rw [← hprop, Matrix.mul_smul, Matrix.smul_mul, smul_comm, hQ, smul_comm]
    linear_combination χ w * hβχ + (1 - β * c) * hχ w
  rw [ScalarCocycle.commPhase_swap, Units.val_inv_eq_inv_val]
  exact eq_inv_of_mul_eq_one_left hβ

end ControlledZGauging
