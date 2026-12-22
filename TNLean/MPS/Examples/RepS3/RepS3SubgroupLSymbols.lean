/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.FusionRing
import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.RepS3SU24NIMRep
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockCoupledPentagon
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.RepS3LocalOcneanuRigidity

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

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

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

/-- Integer numerator table (`2 · F`) of `repS3FSymbols`. -/
def repS3FInt (a b c e v f : Fin 3) : ℤ :=
  match a.val, b.val, c.val, e.val, v.val, f.val with
  | 1, 1, 1, 1, 0, 0 | 1, 1, 1, 1, 0, 1 | 1, 1, 1, 1, 2, 0 => 1
  | 1, 1, 1, 1, 0, 2 | 1, 1, 1, 1, 2, 1 | 1, 1, 1, 1, 2, 2 => -1
  | 1, 1, 1, 1, 1, 1 => 0
  | 1, 1, 1, 2, 1, 1 | 1, 1, 2, 0, 2, 1 | 1, 1, 2, 1, 1, 1 | 1, 1, 2, 2, 0, 1
  | 1, 2, 1, 0, 1, 1 | 1, 2, 1, 2, 1, 1 | 2, 1, 1, 1, 1, 1 => -2
  | _, _, _, _, _, _ => 2

/-- Every entry of `repS3FSymbols` equals `(repS3FInt a b c e p.1 q.1 : ℂ) / 2`. -/
theorem repS3FSymbols_eq_int_div_two (a b c e : Fin 3)
    (p : FusionLeftMultiplicity repS3Fusion a b c e)
    (q : FusionRightMultiplicity repS3Fusion a b c e) :
    repS3FSymbols a b c e p q = (repS3FInt a b c e p.1 q.1 : ℂ) / 2 :=
  rfl

/-- Every multiplicity in `repS3Fusion` is at most `1`. -/
theorem repS3Fusion_le_one (a b c : Fin 3) : repS3Fusion a b c ≤ 1 := by
  suffices ∀ a b c, (id repS3Fusion : Fin 3 → Fin 3 → Fin 3 → ℕ) a b c ≤ 1 from this a b c
  decide +kernel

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

/-- Restrict a `MultiBlockLSymbols repS3Fusion repS3Z1` family to `SingleBlockLSymbols`. -/
def repS3MultiToSingle (L : MultiBlockLSymbols repS3Fusion repS3Z1) :
    SingleBlockLSymbols repS3Fusion ![1, 2, 1] :=
  fun a b ⟨_, i, j⟩ ⟨c, k, μ⟩ ↦
    L a b 0 0
      ⟨0, (finCongr (repS3Z1_eq_singleBlock a 0 0)).symm i,
          (finCongr (repS3Z1_eq_singleBlock b 0 0)).symm j⟩
      ⟨c, (finCongr (repS3Z1_eq_singleBlock c 0 0)).symm k, μ⟩

/-- Canonical multi-block `L`-symbol for the `H = ℤ₁` phase of `Rep(S₃)` (1 block, `π · s = 2 s`).
Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1939–1940). -/
def repS3Z1LSymbol : MultiBlockLSymbols repS3Fusion repS3Z1 :=
  repS3SingleToMulti repS3CanonicalLSymbol

/-- `repS3SingleToMulti` preserves membership in the coupled-pentagon locus. -/
theorem repS3SingleToMulti_mem_coupledPentagonLocus
    {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hL : L ∈ SingleBlockCoupledPentagonLocus repS3FSymbols) :
    repS3SingleToMulti L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols := by
  let eSeq (a b : Fin 3) (x y : Fin 1) :
      SequentialActionMultiplicity repS3Z1 a b x y ≃
        SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ (![1, 2, 1] : Fin 3 → ℕ) c) a b 0 0 :=
    { toFun := fun ⟨z, i, j⟩ ↦
        ⟨0, finCongr (repS3Z1_eq_singleBlock a z y) i, finCongr (repS3Z1_eq_singleBlock b x z) j⟩
      invFun := fun ⟨_, i, j⟩ ↦
        ⟨0, (finCongr (repS3Z1_eq_singleBlock a 0 y)).symm i,
            (finCongr (repS3Z1_eq_singleBlock b x 0)).symm j⟩
      left_inv := fun ⟨z, i, j⟩ ↦ by obtain rfl : z = 0 := Fin.eq_zero z; simp
      right_inv := fun ⟨z, i, j⟩ ↦ by obtain rfl : z = 0 := Fin.eq_zero z; simp }
  let eFus (a b : Fin 3) (x y : Fin 1) :
      FusionActionMultiplicity repS3Fusion repS3Z1 a b x y ≃
        FusionActionMultiplicity repS3Fusion
          (fun c (_ _ : Fin 1) ↦ (![1, 2, 1] : Fin 3 → ℕ) c) a b 0 0 :=
    { toFun := fun ⟨c, k, μ⟩ ↦ ⟨c, finCongr (repS3Z1_eq_singleBlock c x y) k, μ⟩
      invFun := fun ⟨c, k, μ⟩ ↦ ⟨c, (finCongr (repS3Z1_eq_singleBlock c x y)).symm k, μ⟩
      left_inv := fun ⟨c, k, μ⟩ ↦ by simp
      right_inv := fun ⟨c, k, μ⟩ ↦ by simp }
  constructor
  · intro a b x y
    obtain ⟨K, hLK, hKL⟩ := hL.1 a b
    refine ⟨Matrix.of fun q p ↦ K (eFus a b x y q) (eSeq a b x y p), ?_, ?_⟩
    · ext p₁ p₂
      change (∑ q, repS3SingleToMulti L a b x y p₁ q * K (eFus a b x y q) (eSeq a b x y p₂)) =
        (1 : Matrix (SequentialActionMultiplicity repS3Z1 a b x y)
          (SequentialActionMultiplicity repS3Z1 a b x y) ℂ) p₁ p₂
      have hsum : (∑ q, repS3SingleToMulti L a b x y p₁ q * K (eFus a b x y q) (eSeq a b x y p₂)) =
          ∑ q', L a b (eSeq a b x y p₁) q' * K q' (eSeq a b x y p₂) :=
        Fintype.sum_equiv (eFus a b x y) _ _ fun _ ↦ rfl
      rw [hsum, Matrix.one_apply]
      have h1 := congrFun (congrFun hLK (eSeq a b x y p₁)) (eSeq a b x y p₂)
      simpa only [Matrix.mul_apply, Matrix.one_apply, (eSeq a b x y).injective.eq_iff] using h1
    · ext q₁ q₂
      change (∑ p, K (eFus a b x y q₁) (eSeq a b x y p) * repS3SingleToMulti L a b x y p q₂) =
        (1 : Matrix (FusionActionMultiplicity repS3Fusion repS3Z1 a b x y)
          (FusionActionMultiplicity repS3Fusion repS3Z1 a b x y) ℂ) q₁ q₂
      have hsum : (∑ p, K (eFus a b x y q₁) (eSeq a b x y p) * repS3SingleToMulti L a b x y p q₂) =
          ∑ p', K (eFus a b x y q₁) p' * L a b p' (eFus a b x y q₂) :=
        Fintype.sum_equiv (eSeq a b x y) _ _ fun _ ↦ rfl
      rw [hsum, Matrix.one_apply]
      have h1 := congrFun (congrFun hKL (eFus a b x y q₁)) (eFus a b x y q₂)
      simpa only [Matrix.mul_apply, Matrix.one_apply, (eFus a b x y).injective.eq_iff] using h1
  · intro a b c e f x y z w i j k l' μ ν
    obtain rfl : x = 0 := Fin.eq_zero x; obtain rfl : y = 0 := Fin.eq_zero y
    obtain rfl : z = 0 := Fin.eq_zero z; obtain rfl : w = 0 := Fin.eq_zero w
    have hpent := hL.2 a b c e f
      (finCongr (repS3Z1_eq_singleBlock a 0 0) i)
      (finCongr (repS3Z1_eq_singleBlock b 0 0) j)
      (finCongr (repS3Z1_eq_singleBlock c 0 0) k)
      (finCongr (repS3Z1_eq_singleBlock e 0 0) l') μ ν
    have hLHS : ∀ v : Fin 3,
        (∑ n : Fin (repS3Z1 v 0 0), ∑ η : Fin (repS3Fusion a b v), ∑ χ' : Fin (repS3Fusion v c e),
          repS3SingleToMulti L a b 0 0 ⟨0, i, j⟩ ⟨v, n, η⟩ *
            repS3SingleToMulti L v c 0 0 ⟨0, n, k⟩ ⟨e, l', χ'⟩ *
            repS3FSymbols a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
        ∑ n : Fin ((![1, 2, 1] : Fin 3 → ℕ) v), ∑ η : Fin (repS3Fusion a b v),
          ∑ χ' : Fin (repS3Fusion v c e),
            L a b ⟨0, finCongr (repS3Z1_eq_singleBlock a 0 0) i,
                finCongr (repS3Z1_eq_singleBlock b 0 0) j⟩ ⟨v, n, η⟩ *
              L v c ⟨0, n, finCongr (repS3Z1_eq_singleBlock c 0 0) k⟩
                ⟨e, finCongr (repS3Z1_eq_singleBlock e 0 0) l', χ'⟩ *
              repS3FSymbols a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := fun v ↦
      Fintype.sum_equiv (finCongr (repS3Z1_eq_singleBlock v 0 0)) _ _ fun _ ↦ rfl
    have hRHS : (∑ l : Fin (repS3Z1 f 0 0),
          repS3SingleToMulti L b c 0 0 ⟨0, j, k⟩ ⟨f, l, μ⟩ *
            repS3SingleToMulti L a f 0 0 ⟨0, i, l⟩ ⟨e, l', ν⟩) =
        ∑ l : Fin ((![1, 2, 1] : Fin 3 → ℕ) f),
          L b c ⟨0, finCongr (repS3Z1_eq_singleBlock b 0 0) j,
              finCongr (repS3Z1_eq_singleBlock c 0 0) k⟩ ⟨f, l, μ⟩ *
            L a f ⟨0, finCongr (repS3Z1_eq_singleBlock a 0 0) i, l⟩
              ⟨e, finCongr (repS3Z1_eq_singleBlock e 0 0) l', ν⟩ :=
      Fintype.sum_equiv (finCongr (repS3Z1_eq_singleBlock f 0 0)) _ _ fun _ ↦ rfl
    simp_rw [hLHS, hRHS]
    exact hpent

/-- `repS3Z1LSymbol` belongs to `MultiBlockCoupledPentagonLocus repS3FSymbols`. -/
theorem repS3Z1LSymbol_mem_coupledPentagonLocus :
    repS3Z1LSymbol ∈ MultiBlockCoupledPentagonLocus repS3FSymbols :=
  repS3SingleToMulti_mem_coupledPentagonLocus repS3CanonicalLSymbol_mem_coupledPentagonLocus

end RepS3Z1

/-! ### Shared integer checker for multiplicity-free `Rep(S₃)` modules (`ℤ₂`, `ℤ₃`, `S₃`) -/

section RepS3IntCheck

private def repS3FusB (a b c : Fin 3) : Bool :=
  match a.val, b.val, c.val with
  | 0, b, c => b == c
  | 1, 0, c => c == 1
  | 1, 1, _ => true
  | 1, 2, c => c == 1
  | 2, 0, c => c == 2
  | 2, 1, c => c == 1
  | 2, 2, c => c == 0
  | _, _, _ => false

private theorem repS3FusB_eq_true_iff (a b c : Fin 3) :
    repS3FusB a b c = true ↔ 0 < repS3Fusion a b c := by
  suffices ∀ a b c, repS3FusB a b c = true ↔
      0 < (id repS3Fusion : Fin 3 → Fin 3 → Fin 3 → ℕ) a b c from this a b c
  decide +kernel

private def repS3LKOk {s : ℕ} (MB : Fin 3 → Fin s → Fin s → Bool)
    (LInt : Fin 3 → Fin 3 → Fin s → Fin s → Fin s → Fin 3 → ℤ)
    (KInt : Fin 3 → Fin 3 → Fin s → Fin s → Fin 3 → Fin s → ℤ) (prodDen : ℤ) : Bool :=
  (List.finRange 3).all fun a ↦ (List.finRange 3).all fun b ↦
  (List.finRange s).all fun x ↦ (List.finRange s).all fun y ↦
  (List.finRange s).all fun z₁ ↦
    !(MB a z₁ y && MB b x z₁) ||
    (List.finRange s).all fun z₂ ↦
      !(MB a z₂ y && MB b x z₂) ||
      decide (
        ((List.finRange 3).map fun c ↦
            if MB c x y && repS3FusB a b c then LInt a b x y z₁ c * KInt a b x y c z₂
            else 0).sum = if z₁ = z₂ then prodDen else 0)

private def repS3KLOk {s : ℕ} (MB : Fin 3 → Fin s → Fin s → Bool)
    (LInt : Fin 3 → Fin 3 → Fin s → Fin s → Fin s → Fin 3 → ℤ)
    (KInt : Fin 3 → Fin 3 → Fin s → Fin s → Fin 3 → Fin s → ℤ) (prodDen : ℤ) : Bool :=
  (List.finRange 3).all fun a ↦ (List.finRange 3).all fun b ↦
  (List.finRange s).all fun x ↦ (List.finRange s).all fun y ↦
  (List.finRange 3).all fun c₁ ↦
    !(MB c₁ x y && repS3FusB a b c₁) ||
    (List.finRange 3).all fun c₂ ↦
      !(MB c₂ x y && repS3FusB a b c₂) ||
      decide (
        ((List.finRange s).map fun z ↦
            if MB a z y && MB b x z then KInt a b x y c₁ z * LInt a b x y z c₂
            else 0).sum = if c₁ = c₂ then prodDen else 0)

private def repS3PentOk {s : ℕ} (MB : Fin 3 → Fin s → Fin s → Bool)
    (LInt : Fin 3 → Fin 3 → Fin s → Fin s → Fin s → Fin 3 → ℤ) : Bool :=
  (List.finRange 3).all fun b ↦ (List.finRange 3).all fun c ↦ (List.finRange 3).all fun f ↦
    !repS3FusB b c f ||
    (List.finRange 3).all fun a ↦ (List.finRange 3).all fun e ↦
      !repS3FusB a f e ||
      (List.finRange s).all fun x ↦ (List.finRange s).all fun y ↦
        !MB e x y ||
        (List.finRange s).all fun w ↦
          !MB c x w ||
          (List.finRange s).all fun z ↦
            !(MB a z y && MB b w z) ||
            decide (
              ((List.finRange 3).map fun v ↦
                  if MB v w y && repS3FusB a b v && repS3FusB v c e then
                    LInt a b w y z v * LInt v c x y w e * repS3FInt a b c e v f else 0).sum =
              if MB f x z then 2 * (LInt b c x z w f * LInt a f x y z e) else 0)

private theorem sum_fin_eq_list_finRange {n : ℕ} (g : Fin n → ℤ) :
    (∑ i : Fin n, g i) = ((List.finRange n).map g).sum := by
  have huniv : (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset := by
    ext i; simp
  rw [huniv, List.sum_toFinset g (List.nodup_finRange n)]

private theorem mem_coupledPentagonLocus_repS3_of_bool {s : ℕ}
    (M : Fin 3 → Fin s → Fin s → ℕ) (hM1 : ∀ a x y, M a x y ≤ 1)
    (MB : Fin 3 → Fin s → Fin s → Bool) (hMB : ∀ a x y, MB a x y = true ↔ 0 < M a x y)
    (LInt : Fin 3 → Fin 3 → Fin s → Fin s → Fin s → Fin 3 → ℤ) (Lden : ℕ) (hLd : Lden ≠ 0)
    (KInt : Fin 3 → Fin 3 → Fin s → Fin s → Fin 3 → Fin s → ℤ) (Kden : ℕ) (hKd : Kden ≠ 0)
    (hLK_ok : repS3LKOk MB LInt KInt (Lden * Kden : ℤ) = true)
    (hKL_ok : repS3KLOk MB LInt KInt (Lden * Kden : ℤ) = true)
    (hPent_ok : repS3PentOk MB LInt = true) :
    (fun a b x y p q ↦ (LInt a b x y p.1 q.1 : ℂ) / (Lden : ℂ) :
      MultiBlockLSymbols repS3Fusion M) ∈ MultiBlockCoupledPentagonLocus repS3FSymbols := by
  have hsubM : ∀ {u : Fin 3} {v w : Fin s} (i₁ i₂ : Fin (M u v w)), i₁ = i₂ :=
    fun {u v w} i₁ i₂ ↦ Fin.ext (by have := hM1 u v w; omega)
  have hsubN : ∀ {u v w : Fin 3} (μ₁ μ₂ : Fin (repS3Fusion u v w)), μ₁ = μ₂ :=
    fun {u v w} μ₁ μ₂ ↦ Fin.ext (by have := repS3Fusion_le_one u v w; omega)
  have hLdC : (Lden : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hLd
  have hKdC : (Kden : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hKd
  have hLKdC : (Lden : ℂ) * (Kden : ℂ) ≠ 0 := mul_ne_zero hLdC hKdC
  have hLK_int : ∀ (a b : Fin 3) (x y z₁ z₂ : Fin s),
      0 < M a z₁ y → 0 < M b x z₁ → 0 < M a z₂ y → 0 < M b x z₂ →
      (∑ c : Fin 3, if 0 < M c x y ∧ 0 < repS3Fusion a b c then
          LInt a b x y z₁ c * KInt a b x y c z₂ else 0) =
        if z₁ = z₂ then (Lden * Kden : ℤ) else 0 := by
    intro a b x y z₁ z₂ h1 h2 h3 h4
    rw [sum_fin_eq_list_finRange]
    simp only [repS3LKOk, List.all_eq_true, List.mem_finRange, forall_true_left,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hLK_ok
    have h := ((hLK_ok a b x y z₁).resolve_left (by simp [(hMB _ _ _).mpr h1, (hMB _ _ _).mpr h2])
      z₂).resolve_left (by simp [(hMB _ _ _).mpr h3, (hMB _ _ _).mpr h4])
    simpa only [Bool.and_eq_true, hMB, repS3FusB_eq_true_iff] using h
  have hKL_int : ∀ (a b c₁ c₂ : Fin 3) (x y : Fin s),
      0 < M c₁ x y → 0 < repS3Fusion a b c₁ → 0 < M c₂ x y → 0 < repS3Fusion a b c₂ →
      (∑ z : Fin s, if 0 < M a z y ∧ 0 < M b x z then
          KInt a b x y c₁ z * LInt a b x y z c₂ else 0) =
        if c₁ = c₂ then (Lden * Kden : ℤ) else 0 := by
    intro a b c₁ c₂ x y h1 h2 h3 h4
    rw [sum_fin_eq_list_finRange]
    simp only [repS3KLOk, List.all_eq_true, List.mem_finRange, forall_true_left,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hKL_ok
    have h := ((hKL_ok a b x y c₁).resolve_left
        (by simp [(hMB _ _ _).mpr h1, (repS3FusB_eq_true_iff _ _ _).mpr h2]) c₂).resolve_left
      (by simp [(hMB _ _ _).mpr h3, (repS3FusB_eq_true_iff _ _ _).mpr h4])
    simpa only [Bool.and_eq_true, hMB] using h
  have hPent_int : ∀ (a b c e f : Fin 3) (x y z w : Fin s),
      0 < M a z y → 0 < M b w z → 0 < M c x w → 0 < M e x y →
      0 < repS3Fusion b c f → 0 < repS3Fusion a f e →
      (∑ v : Fin 3, if 0 < M v w y ∧ 0 < repS3Fusion a b v ∧ 0 < repS3Fusion v c e then
          LInt a b w y z v * LInt v c x y w e * repS3FInt a b c e v f else 0) =
        if 0 < M f x z then 2 * (LInt b c x z w f * LInt a f x y z e) else 0 := by
    intro a b c e f x y z w hi hj hk hl' hμ hν
    rw [sum_fin_eq_list_finRange]
    simp only [repS3PentOk, List.all_eq_true, List.mem_finRange, forall_true_left,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hPent_ok
    have h1 := (hPent_ok b c f).resolve_left (by simp [(repS3FusB_eq_true_iff _ _ _).mpr hμ]) a e
    have h2 := h1.resolve_left (by simp [(repS3FusB_eq_true_iff _ _ _).mpr hν]) x y
    have h3 := h2.resolve_left (by simp [(hMB _ _ _).mpr hl']) w
    have h4 := h3.resolve_left (by simp [(hMB _ _ _).mpr hk]) z
    have h5 := h4.resolve_left (by simp [(hMB _ _ _).mpr hi, (hMB _ _ _).mpr hj])
    simpa only [Bool.and_eq_true, hMB, repS3FusB_eq_true_iff, and_assoc] using h5
  constructor
  · intro a b x y
    refine ⟨Matrix.of fun q p ↦ (KInt a b x y q.1 p.1 : ℂ) / (Kden : ℂ), ?_, ?_⟩
    · ext ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩
      have hLHS : (∑ q : FusionActionMultiplicity repS3Fusion M a b x y,
          ((LInt a b x y z₁ q.1 : ℂ) / (Lden : ℂ)) * ((KInt a b x y q.1 z₂ : ℂ) / (Kden : ℂ))) =
          ((∑ c : Fin 3, if 0 < M c x y ∧ 0 < repS3Fusion a b c then
              LInt a b x y z₁ c * KInt a b x y c z₂ else 0 : ℤ) : ℂ) /
            ((Lden : ℂ) * (Kden : ℂ)) := by
        rw [Fintype.sum_sigma, Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Fintype.sum_prod_type]
        by_cases hc : 0 < M c x y ∧ 0 < repS3Fusion a b c
        · simp only [hc.1, hc.2, and_self, ↓reduceIte, Int.cast_mul]
          rw [Finset.sum_eq_single ⟨0, hc.1⟩ (fun k _ hk ↦ (hk (hsubM k _)).elim) (by simp),
            Finset.sum_eq_single ⟨0, hc.2⟩ (fun μ _ hμ ↦ (hμ (hsubN μ _)).elim) (by simp)]
          ring
        · simp only [hc, ↓reduceIte, Int.cast_zero, zero_div]
          exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun μ _ ↦
            (hc ⟨Nat.pos_of_ne_zero (Fin.pos k).ne', Nat.pos_of_ne_zero (Fin.pos μ).ne'⟩).elim
      change (∑ q : FusionActionMultiplicity repS3Fusion M a b x y,
          ((LInt a b x y z₁ q.1 : ℂ) / (Lden : ℂ)) * ((KInt a b x y q.1 z₂ : ℂ) / (Kden : ℂ))) =
        (1 : Matrix (SequentialActionMultiplicity M a b x y)
          (SequentialActionMultiplicity M a b x y) ℂ) ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩
      rw [hLHS, hLK_int a b x y z₁ z₂ (Nat.pos_of_ne_zero (Fin.pos i₁).ne')
        (Nat.pos_of_ne_zero (Fin.pos j₁).ne') (Nat.pos_of_ne_zero (Fin.pos i₂).ne')
        (Nat.pos_of_ne_zero (Fin.pos j₂).ne'), Matrix.one_apply]
      by_cases hz : z₁ = z₂
      · subst hz; rw [hsubM i₁ i₂, hsubM j₁ j₂]; simp [div_self hLKdC]
      · have hne : (⟨z₁, i₁, j₁⟩ : SequentialActionMultiplicity M a b x y) ≠ ⟨z₂, i₂, j₂⟩ :=
          fun h ↦ hz (Sigma.mk.inj_iff.mp h).1
        simp [hz, hne]
    · ext ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩
      have hLHS : (∑ p : SequentialActionMultiplicity M a b x y,
          ((KInt a b x y c₁ p.1 : ℂ) / (Kden : ℂ)) * ((LInt a b x y p.1 c₂ : ℂ) / (Lden : ℂ))) =
          ((∑ z : Fin s, if 0 < M a z y ∧ 0 < M b x z then
              KInt a b x y c₁ z * LInt a b x y z c₂ else 0 : ℤ) : ℂ) /
            ((Lden : ℂ) * (Kden : ℂ)) := by
        rw [Fintype.sum_sigma, Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Fintype.sum_prod_type]
        by_cases hz : 0 < M a z y ∧ 0 < M b x z
        · simp only [hz.1, hz.2, and_self, ↓reduceIte, Int.cast_mul]
          rw [Finset.sum_eq_single ⟨0, hz.1⟩ (fun i _ hi ↦ (hi (hsubM i _)).elim) (by simp),
            Finset.sum_eq_single ⟨0, hz.2⟩ (fun j _ hj ↦ (hj (hsubM j _)).elim) (by simp)]
          ring
        · simp only [hz, ↓reduceIte, Int.cast_zero, zero_div]
          exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
            (hz ⟨Nat.pos_of_ne_zero (Fin.pos i).ne', Nat.pos_of_ne_zero (Fin.pos j).ne'⟩).elim
      change (∑ p : SequentialActionMultiplicity M a b x y,
          ((KInt a b x y c₁ p.1 : ℂ) / (Kden : ℂ)) * ((LInt a b x y p.1 c₂ : ℂ) / (Lden : ℂ))) =
        (1 : Matrix (FusionActionMultiplicity repS3Fusion M a b x y)
          (FusionActionMultiplicity repS3Fusion M a b x y) ℂ) ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩
      rw [hLHS, hKL_int a b c₁ c₂ x y (Nat.pos_of_ne_zero (Fin.pos k₁).ne')
        (Nat.pos_of_ne_zero (Fin.pos μ₁).ne') (Nat.pos_of_ne_zero (Fin.pos k₂).ne')
        (Nat.pos_of_ne_zero (Fin.pos μ₂).ne'), Matrix.one_apply]
      by_cases hc : c₁ = c₂
      · subst hc; rw [hsubM k₁ k₂, hsubN μ₁ μ₂]; simp [div_self hLKdC]
      · have hne : (⟨c₁, k₁, μ₁⟩ : FusionActionMultiplicity repS3Fusion M a b x y) ≠
            ⟨c₂, k₂, μ₂⟩ := fun h ↦ hc (Sigma.mk.inj_iff.mp h).1
        simp [hc, hne]
  · intro a b c e f x y z w i j k l' μ ν
    have hLHS : (∑ v : Fin 3, ∑ n : Fin (M v w y), ∑ η : Fin (repS3Fusion a b v),
          ∑ χ' : Fin (repS3Fusion v c e),
          ((LInt a b w y z v : ℂ) / (Lden : ℂ)) * ((LInt v c x y w e : ℂ) / (Lden : ℂ)) *
            repS3FSymbols a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
        ((∑ v : Fin 3, if 0 < M v w y ∧ 0 < repS3Fusion a b v ∧ 0 < repS3Fusion v c e then
            LInt a b w y z v * LInt v c x y w e * repS3FInt a b c e v f else 0 : ℤ) : ℂ) /
          (2 * (Lden : ℂ) ^ 2) := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : 0 < M v w y ∧ 0 < repS3Fusion a b v ∧ 0 < repS3Fusion v c e
      · simp only [hv.1, hv.2.1, hv.2.2, and_self, ↓reduceIte, Int.cast_mul]
        rw [Finset.sum_eq_single ⟨0, hv.1⟩ (fun n _ hn ↦ (hn (hsubM n _)).elim) (by simp),
          Finset.sum_eq_single ⟨0, hv.2.1⟩ (fun η _ hη ↦ (hη (hsubN η _)).elim) (by simp),
          Finset.sum_eq_single ⟨0, hv.2.2⟩ (fun χ' _ hχ ↦ (hχ (hsubN χ' _)).elim) (by simp),
          repS3FSymbols_eq_int_div_two]
        ring
      · simp only [hv, ↓reduceIte, Int.cast_zero, zero_div]
        exact Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun η _ ↦
          Finset.sum_eq_zero fun χ' _ ↦ (hv ⟨Nat.pos_of_ne_zero (Fin.pos n).ne',
            Nat.pos_of_ne_zero (Fin.pos η).ne', Nat.pos_of_ne_zero (Fin.pos χ').ne'⟩).elim
    have hRHS : (∑ l : Fin (M f x z),
          ((LInt b c x z w f : ℂ) / (Lden : ℂ)) * ((LInt a f x y z e : ℂ) / (Lden : ℂ))) =
        ((if 0 < M f x z then 2 * (LInt b c x z w f * LInt a f x y z e) else 0 : ℤ) : ℂ) /
          (2 * (Lden : ℂ) ^ 2) := by
      by_cases hf : 0 < M f x z
      · simp only [hf, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
        rw [Finset.sum_eq_single ⟨0, hf⟩ (fun l _ hl ↦ (hl (hsubM l _)).elim) (by simp)]
        field_simp
      · simp only [hf, ↓reduceIte, Int.cast_zero, zero_div]
        exact Finset.sum_eq_zero fun l _ ↦ (hf (Nat.pos_of_ne_zero (Fin.pos l).ne')).elim
    rw [hLHS, hRHS, hPent_int a b c e f x y z w (Nat.pos_of_ne_zero (Fin.pos i).ne')
      (Nat.pos_of_ne_zero (Fin.pos j).ne') (Nat.pos_of_ne_zero (Fin.pos k).ne')
      (Nat.pos_of_ne_zero (Fin.pos l').ne') (Nat.pos_of_ne_zero (Fin.pos μ).ne')
      (Nat.pos_of_ne_zero (Fin.pos ν).ne')]

end RepS3IntCheck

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

private def repS3Z2B (a : Fin 3) (x y : Fin 2) : Bool :=
  match a.val with
  | 0 => x == y
  | 1 => true
  | _ => x != y

/-- `repS3Z2LSymbol` belongs to `MultiBlockCoupledPentagonLocus repS3FSymbols`. -/
theorem repS3Z2LSymbol_mem_coupledPentagonLocus :
    repS3Z2LSymbol ∈ MultiBlockCoupledPentagonLocus repS3FSymbols := by
  have hEq : repS3Z2LSymbol =
      fun a b x y p q ↦ (repS3Z2Int a b x y p.1 q.1 : ℂ) / ((1 : ℕ) : ℂ) := by
    funext a b x y p q; simp [repS3Z2LSymbol]
  rw [hEq]
  exact mem_coupledPentagonLocus_repS3_of_bool repS3Z2 repS3Z2_le_one repS3Z2B
    (show ∀ a x y, repS3Z2B a x y = true ↔
      0 < (id repS3Z2 : Fin 3 → Fin 2 → Fin 2 → ℕ) a x y by decide +kernel)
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

private def repS3Z3B (a x y : Fin 3) : Bool :=
  match a.val with
  | 1 => x != y
  | _ => x == y

/-- `repS3Z3LSymbol` belongs to `MultiBlockCoupledPentagonLocus repS3FSymbols`. -/
theorem repS3Z3LSymbol_mem_coupledPentagonLocus :
    repS3Z3LSymbol ∈ MultiBlockCoupledPentagonLocus repS3FSymbols := by
  have hEq : repS3Z3LSymbol =
      fun a b x y p q ↦ (repS3Z3Int a b x y p.1 q.1 : ℂ) / ((1 : ℕ) : ℂ) := by
    funext a b x y p q; simp [repS3Z3LSymbol]
  rw [hEq]
  exact mem_coupledPentagonLocus_repS3_of_bool repS3Z3 repS3Z3_le_one repS3Z3B
    (show ∀ a x y, repS3Z3B a x y = true ↔
      0 < (id repS3Z3 : Fin 3 → Fin 3 → Fin 3 → ℕ) a x y by decide +kernel)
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
  exact mem_coupledPentagonLocus_repS3_of_bool repS3Fusion repS3Fusion_le_one repS3FusB
    repS3FusB_eq_true_iff repS3Reg2Int 2 (by decide) (fun a b x y c z ↦ repS3FInt a b x y c z) 2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end RepS3Subgroups

end MPSTensor.MPOSymmetry
