/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.FusionRing
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.RepS3SingleBlockUniqueness

/-!
# Canonical coupled-pentagon `L`-symbols for all four `Rep(S₃)` subgroup phases

Constructs explicit rational coupled-pentagon `L`-symbols in
`MultiBlockCoupledPentagonLocus repS3FSymbols` for all four indecomposable module categories of
`Rep(S₃)` labeled by the conjugacy classes of subgroups `H ∈ {ℤ₁, ℤ₂, ℤ₃, S₃}`:

* `MPSTensor.MPOSymmetry.isFusionRing_repS3Fusion`: `repS3Fusion` is a rank-3 self-dual fusion ring.
* `MPSTensor.MPOSymmetry.repS3FSymbols_eq_int_div_two`: explicit `½ℤ` entry formula for
  `repS3FSymbols`.
* `MPSTensor.MPOSymmetry.repS3Z1LSymbol` (`H = ℤ₁`, 1 block, `π · s = 2 s`, lifted from
  `repS3CanonicalLSymbol`).
* `MPSTensor.MPOSymmetry.repS3Z2LSymbol` (`H = ℤ₂`, 2 blocks, integer entries in `{-2, -1, 1, 2}`).
* `MPSTensor.MPOSymmetry.repS3Z3LSymbol` (`H = ℤ₃`, 3 blocks, entries in `{-1, 1}`).
* `MPSTensor.MPOSymmetry.repS3RegularLSymbol` (`H = S₃`, 3 blocks, regular module `L = F⁻¹` in
  `½ℤ`).

Each canonical solution is proved to belong to `MultiBlockCoupledPentagonLocus repS3FSymbols`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §6.1 (`sec:examples`, `Rep(S₃)`,
lines 1933–1989).
-/

@[expose] public section

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

section RepS3FusionRingAndF

/-- `repS3Fusion` is a rank-3 fusion ring with unit `0` (`1`) and trivial self-duality `id`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, line 1934). -/
theorem isFusionRing_repS3Fusion : MPOTensor.IsFusionRing repS3Fusion 0 id where
  assoc := by decide +kernel
  isFusionUnit := isFusionUnit_repS3Fusion
  dual_dual _ := rfl
  apply_unit := by decide +kernel
  dual_anti := show ∀ a b c, (id repS3Fusion : Fin 3 → Fin 3 → Fin 3 → ℕ) b a c =
      (id repS3Fusion : Fin 3 → Fin 3 → Fin 3 → ℕ) a b c by decide +kernel

/-- Every entry of `repS3FSymbols` equals `(repS3FInt a b c e p.1 q.1 : ℂ) / 2`. -/
theorem repS3FSymbols_eq_int_div_two (a b c e : Fin 3)
    (p : FusionLeftMultiplicity repS3Fusion a b c e)
    (q : FusionRightMultiplicity repS3Fusion a b c e) :
    repS3FSymbols a b c e p q = (repS3FInt a b c e p.1 q.1 : ℂ) / 2 :=
  rfl

/-- Unit normalization of `repS3FSymbols` at `(0, 0, c, c)`. -/
theorem repS3FSymbols_unit_left (c : Fin 3)
    (p : FusionLeftMultiplicity repS3Fusion 0 0 c c)
    (q : FusionRightMultiplicity repS3Fusion 0 0 c c) :
    repS3FSymbols 0 0 c c p q = 1 := by
  rw [repS3FSymbols_eq_int_div_two]
  have h2 : repS3FInt 0 0 c c p.1 q.1 = 2 := by
    rcases p with ⟨v, _, _⟩; rcases q with ⟨f, _, _⟩
    fin_cases c <;> fin_cases v <;> fin_cases f <;> rfl
  rw [h2]; norm_num

/-- Unit normalization of `repS3FSymbols` at `(a, 0, 0, a)`. -/
theorem repS3FSymbols_unit_right (a : Fin 3)
    (p : FusionLeftMultiplicity repS3Fusion a 0 0 a)
    (q : FusionRightMultiplicity repS3Fusion a 0 0 a) :
    repS3FSymbols a 0 0 a p q = 1 := by
  rw [repS3FSymbols_eq_int_div_two]
  have h2 : repS3FInt a 0 0 a p.1 q.1 = 2 := by
    rcases p with ⟨v, _, _⟩; rcases q with ⟨f, _, _⟩
    fin_cases a <;> fin_cases v <;> fin_cases f <;> rfl
  rw [h2]; norm_num

end RepS3FusionRingAndF

/-! ### Subgroup `H = ℤ₁` (lifted from `repS3CanonicalLSymbol`) -/

section RepS3Z1

/-- Entry equality between `repS3Z1 a x y` and the single-block multiplicity vector `![1, 2, 1]`. -/
theorem repS3Z1_eq_singleBlock (a : Fin 3) (x y : Fin 1) :
    repS3Z1 a x y = (![1, 2, 1] : Fin 3 → ℕ) a := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;> rfl

/-- Lift a single-block `Rep(S₃)` `L`-symbol family (`m = ![1, 2, 1]`) to
`MultiBlockLSymbols repS3Fusion repS3Z1`. -/
def repS3SingleToMulti (L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]) :
    MultiBlockLSymbols repS3Fusion repS3Z1 :=
  fun a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩ ↦
    L a b ⟨0, finCongr (repS3Z1_eq_singleBlock a z y) i, finCongr (repS3Z1_eq_singleBlock b x z) j⟩
      ⟨c, finCongr (repS3Z1_eq_singleBlock c x y) k, μ⟩

/-- Canonical multi-block `L`-symbol for the `H = ℤ₁` phase of `Rep(S₃)` (1 block, `π · s = 2 s`).
Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1939–1940). -/
def repS3Z1LSymbol : MultiBlockLSymbols repS3Fusion repS3Z1 :=
  repS3SingleToMulti repS3CanonicalLSymbol

/-- For one block with multiplicities `M a x y = m a`, the multi-block coupled pentagon equations
are the single-block ones. -/
private theorem mem_coupledPentagonLocus_of_eq_singleBlock {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {F : FusionFSymbols Nf} {m : Fin r → ℕ} {M : Fin r → Fin 1 → Fin 1 → ℕ}
    (h : ∀ a x y, M a x y = m a) {L : SingleBlockLSymbols Nf m}
    (hL : L ∈ SingleBlockCoupledPentagonLocus F) :
    (fun a b x y p q ↦ L a b ⟨0, finCongr (h a p.1 y) p.2.1, finCongr (h b x p.1) p.2.2⟩
        ⟨q.1, finCongr (h q.1 x y) q.2.1, q.2.2⟩ : MultiBlockLSymbols Nf M) ∈
      MultiBlockCoupledPentagonLocus F := by
  obtain rfl : M = fun a _ _ ↦ m a := funext fun a ↦ funext fun x ↦ funext fun y ↦ h a x y
  refine (congrArg (· ∈ MultiBlockCoupledPentagonLocus F) ?_).mpr
    ((mem_singleBlockCoupledPentagonLocus_iff_multiBlock F L).mp hL)
  ext a b x y ⟨z, i, j⟩ q
  obtain rfl := Fin.eq_zero z
  rfl

/-- `repS3SingleToMulti` preserves membership in the coupled-pentagon locus. -/
theorem repS3SingleToMulti_mem_coupledPentagonLocus
    {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hL : L ∈ SingleBlockCoupledPentagonLocus repS3FSymbols) :
    repS3SingleToMulti L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols :=
  mem_coupledPentagonLocus_of_eq_singleBlock repS3Z1_eq_singleBlock hL

/-- `repS3Z1LSymbol` belongs to `MultiBlockCoupledPentagonLocus repS3FSymbols`. -/
theorem repS3Z1LSymbol_mem_coupledPentagonLocus :
    repS3Z1LSymbol ∈ MultiBlockCoupledPentagonLocus repS3FSymbols :=
  repS3SingleToMulti_mem_coupledPentagonLocus repS3CanonicalLSymbol_mem_coupledPentagonLocus

end RepS3Z1

/-! ### Integer identities for multiplicity-free `Rep(S₃)` modules (`ℤ₂`, `ℤ₃`, `S₃`) -/

section RepS3IntIdentities

/-- Rational `L`-symbols `LInt / Lden` with inverse `KInt / Kden` solve the coupled pentagon
equations if the corresponding integer identities, weighted by the multiplicities, hold. The rows
and columns are equinumerous, so a left inverse suffices. The fusion multiplicities are passed as a
function `N`, since instance search does not decide quantifiers over the entries of a matrix. -/
private theorem mem_coupledPentagonLocus_repS3_of_int {s : ℕ}
    (N : Fin 3 → Fin 3 → Fin 3 → ℕ) (hN : N = repS3Fusion) (M : Fin 3 → Fin s → Fin s → ℕ)
    (LInt : Fin 3 → Fin 3 → Fin s → Fin s → Fin s → Fin 3 → ℤ) (Lden : ℕ) (hLd : Lden ≠ 0)
    (KInt : Fin 3 → Fin 3 → Fin s → Fin s → Fin 3 → Fin s → ℤ) (Kden : ℕ) (hKd : Kden ≠ 0)
    (hcard : ∀ a b x y, ∑ z, M a z y * M b x z = ∑ c, M c x y * N a b c)
    (hKL : ∀ a b x y, ∀ q₁ q₂ : (c : Fin 3) × Fin (M c x y) × Fin (N a b c),
      ∑ z, (M a z y * (M b x z * (KInt a b x y q₁.1 z * LInt a b x y z q₂.1)) : ℤ) =
        if q₁ = q₂ then (Lden * Kden : ℤ) else 0)
    (hPent : ∀ b c f, 0 < N b c f → ∀ a e, 0 < N a f e →
      ∀ x y, 0 < M e x y → ∀ w, 0 < M c x w → ∀ z, 0 < M a z y → 0 < M b w z →
      (∑ v, M v w y * (N a b v * (N v c e *
          (LInt a b w y z v * LInt v c x y w e * repS3FInt a b c e v f))) : ℤ) =
        2 * (M f x z * (LInt b c x z w f * LInt a f x y z e))) :
    (fun a b x y p q ↦ (LInt a b x y p.1 q.1 : ℂ) / (Lden : ℂ) :
      MultiBlockLSymbols repS3Fusion M) ∈ MultiBlockCoupledPentagonLocus repS3FSymbols := by
  subst hN
  have hLdC : (Lden : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hLd
  have hKdC : (Kden : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hKd
  constructor
  · intro a b x y
    let K : Matrix (FusionActionMultiplicity repS3Fusion M a b x y)
      (SequentialActionMultiplicity M a b x y) ℂ := fun q p ↦ (KInt a b x y q.1 p.1 : ℂ) / Kden
    let L : Matrix (SequentialActionMultiplicity M a b x y)
      (FusionActionMultiplicity repS3Fusion M a b x y) ℂ :=
      fun p q ↦ (LInt a b x y p.1 q.1 : ℂ) / Lden
    have hcard' : Fintype.card (SequentialActionMultiplicity M a b x y) =
        Fintype.card (FusionActionMultiplicity repS3Fusion M a b x y) := by
      simpa only [SequentialActionMultiplicity, FusionActionMultiplicity, Fintype.card_sigma,
        Fintype.card_prod, Fintype.card_fin] using hcard a b x y
    suffices h : K * L = 1 from ⟨K, (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard').2 h, h⟩
    ext q₁ q₂
    have h := congrArg (Int.cast : ℤ → ℂ) (hKL a b x y q₁ q₂)
    push_cast at h
    change (∑ p : SequentialActionMultiplicity M a b x y, (KInt a b x y q₁.1 p.1 : ℂ) /
      Kden * ((LInt a b x y p.1 q₂.1 : ℂ) / Lden)) = (1 : Matrix _ _ ℂ) q₁ q₂
    simp only [div_mul_div_comm, ← Finset.sum_div, Matrix.one_apply, Fintype.sum_sigma,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, mul_assoc]
    refine (congrArg (· / _) h).trans ?_
    split_ifs
    · field_simp
    · simp
  · intro a b c e f x y z w i j k l' μ ν
    have h := congrArg (Int.cast : ℤ → ℂ)
      (hPent b c f μ.pos a e ν.pos x y l'.pos w k.pos z i.pos j.pos)
    push_cast at h
    simp only [repS3FSymbols_eq_int_div_two, div_mul_div_comm, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (congrArg (· / _) h).trans (by field_simp)

end RepS3IntIdentities

/-! ### Canonical solutions for `H = ℤ₂`, `H = ℤ₃`, and `H = S₃` -/

section RepS3Subgroups

/-- Every multiplicity in `repS3Z2` is at most `1`. -/
theorem repS3Z2_le_one (a : Fin 3) (x y : Fin 2) : repS3Z2 a x y ≤ 1 := by
  suffices ∀ a x y, (id repS3Z2 : Fin 3 → Fin 2 → Fin 2 → ℕ) a x y ≤ 1 from this a x y
  decide +kernel

/-- Integer entry table (`{-2, -1, 1, 2}`) for the canonical `H = ℤ₂` `L`-symbol of `Rep(S₃)`. -/
def repS3Z2Int (a b : Fin 3) (x y z : Fin 2) (c : Fin 3) : ℤ :=
  if a = 1 ∧ b = 1 then
    if c = 1 then (if x = y then 1 else -1)
    else (if x = 0 then 1 else -1) * (if z = 0 then 1 else -1) * 2
  else 1

private def repS3Z2Inv4Int (a b : Fin 3) (x y : Fin 2) (c : Fin 3) (z : Fin 2) : ℤ :=
  if a = 1 ∧ b = 1 then
    if c = 1 then (if x = y then 2 else -2)
    else (if x = 0 then 1 else -1) * (if z = 0 then 1 else -1)
  else 4

/-- Canonical integer-valued multi-block `L`-symbol for the `H = ℤ₂` phase of `Rep(S₃)`
(2 blocks, `π · x = π · y = x + y`, `ψ` swaps `x, y`).
Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1943–1957). -/
def repS3Z2LSymbol : MultiBlockLSymbols repS3Fusion repS3Z2 :=
  fun a b x y p q ↦ (repS3Z2Int a b x y p.1 q.1 : ℂ)

/-- `repS3Z2LSymbol` belongs to `MultiBlockCoupledPentagonLocus repS3FSymbols`. -/
theorem repS3Z2LSymbol_mem_coupledPentagonLocus :
    repS3Z2LSymbol ∈ MultiBlockCoupledPentagonLocus repS3FSymbols := by
  have hEq : repS3Z2LSymbol =
      fun a b x y p q ↦ (repS3Z2Int a b x y p.1 q.1 : ℂ) / ((1 : ℕ) : ℂ) := by
    funext a b x y p q; simp [repS3Z2LSymbol]
  rw [hEq]
  exact mem_coupledPentagonLocus_repS3_of_int (id repS3Fusion) rfl (id repS3Z2)
    repS3Z2Int 1 one_ne_zero repS3Z2Inv4Int 4 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every multiplicity in `repS3Z3` is at most `1`. -/
theorem repS3Z3_le_one (a x y : Fin 3) : repS3Z3 a x y ≤ 1 := by
  suffices ∀ a x y, (id repS3Z3 : Fin 3 → Fin 3 → Fin 3 → ℕ) a x y ≤ 1 from this a x y
  decide +kernel

/-- Cyclic orientation sign `sgn3 x y ∈ {1, -1}` on distinct labels `x ≠ y` in `Fin 3`
(`+1` for `y ≡ x + 1 mod 3`, `-1` for `y ≡ x + 2 mod 3`). -/
def repS3CyclicSign (x y : Fin 3) : ℤ :=
  if (y.val + 3 - x.val) % 3 = 1 then 1 else -1

/-- Integer entry table (`{-1, 1}`) for the canonical `H = ℤ₃` `L`-symbol of `Rep(S₃)`. -/
def repS3Z3Int (a b x y z c : Fin 3) : ℤ :=
  if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then repS3CyclicSign x y
  else if a = 1 ∧ b = 1 ∧ x = y ∧ c = 2 then -repS3CyclicSign x z
  else 1

private def repS3Z3Inv2Int (a b x y c z : Fin 3) : ℤ :=
  if a = 1 ∧ b = 1 ∧ x = y then
    if c = 2 then -repS3CyclicSign x z else 1
  else 2 * repS3Z3Int a b x y z c

/-- Canonical `{±1}`-valued multi-block `L`-symbol for the `H = ℤ₃` phase of `Rep(S₃)`
(3 blocks, `π · x = y + z` cyclically, `ψ` fixing every block).
Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1959–1972, with the corrected `ψ`
row of `docs/paper-gaps/glm23_reps3_z3_table.tex`). -/
def repS3Z3LSymbol : MultiBlockLSymbols repS3Fusion repS3Z3 :=
  fun a b x y p q ↦ (repS3Z3Int a b x y p.1 q.1 : ℂ)

/-- `repS3Z3LSymbol` belongs to `MultiBlockCoupledPentagonLocus repS3FSymbols`. -/
theorem repS3Z3LSymbol_mem_coupledPentagonLocus :
    repS3Z3LSymbol ∈ MultiBlockCoupledPentagonLocus repS3FSymbols := by
  have hEq : repS3Z3LSymbol =
      fun a b x y p q ↦ (repS3Z3Int a b x y p.1 q.1 : ℂ) / ((1 : ℕ) : ℂ) := by
    funext a b x y p q; simp [repS3Z3LSymbol]
  rw [hEq]
  exact mem_coupledPentagonLocus_repS3_of_int (id repS3Fusion) rfl (id repS3Z3)
    repS3Z3Int 1 one_ne_zero repS3Z3Inv2Int 2 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Integer numerator table (`2 · L`, equal to `2 · F⁻¹`) for the canonical `H = S₃` regular
`L`-symbol of `Rep(S₃)`. -/
def repS3Reg2Int (a b x y z c : Fin 3) : ℤ :=
  if a = 1 ∧ b = 1 ∧ x = 1 ∧ y = 1 then
    match z.val, c.val with
    | 0, 0 | 0, 1 | 0, 2 | 2, 1 => 1
    | 1, 0 => 2
    | 1, 1 => 0
    | 1, 2 => -2
    | _, _ => -1
  else repS3FInt a b x y c z

/-- Canonical `½ℤ`-valued multi-block `L`-symbol for the `H = S₃` regular phase of `Rep(S₃)`
(3 blocks, `L = F⁻¹`).
Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1974–1987). -/
def repS3RegularLSymbol : MultiBlockLSymbols repS3Fusion repS3Fusion :=
  fun a b x y p q ↦ (repS3Reg2Int a b x y p.1 q.1 : ℂ) / 2

/-- `repS3RegularLSymbol` belongs to `MultiBlockCoupledPentagonLocus repS3FSymbols`. -/
theorem repS3RegularLSymbol_mem_coupledPentagonLocus :
    repS3RegularLSymbol ∈ MultiBlockCoupledPentagonLocus repS3FSymbols := by
  have hEq : repS3RegularLSymbol =
      fun a b x y p q ↦ (repS3Reg2Int a b x y p.1 q.1 : ℂ) / ((2 : ℕ) : ℂ) := by
    funext a b x y p q; simp [repS3RegularLSymbol]
  rw [hEq]
  exact mem_coupledPentagonLocus_repS3_of_int (id repS3Fusion) rfl (id repS3Fusion)
    repS3Reg2Int 2 (by decide) (fun a b x y c z ↦ repS3FInt a b x y c z) 2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end RepS3Subgroups

end MPSTensor.MPOSymmetry
