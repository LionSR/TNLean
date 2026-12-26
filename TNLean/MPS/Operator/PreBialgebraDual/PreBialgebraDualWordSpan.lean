/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PreBialgebraDual.PreBialgebraDualWeakHopf
public import TNLean.MPS.Operator.Fusion.BoundaryZipper
public import TNLean.MPS.Operator.Product.BlockOp
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge

/-!
# Blocked zipper fusion family and boundary star from finite-length word spanning

For multi-block families (`r > 1`), simultaneous one-site spanning can fail for dimensional
reasons even when simultaneous length-`L` word spanning (`MPSTensor.WordTupleSpanTop T L`) holds
for some `L > 0`. Built on the generic alphabet boundary pre-bialgebra and unblocked weak-Hopf
representation stack in `PreBialgebraDualWeakHopf`:

1. `CompleteZipperFusionFamily.ofWordSpan` forms the `L`-blocked complete zipper fusion family on
   `Fin L → Fin d` using the exact length-1 biorthogonal fusion maps `(V, W)`. Its fusion
   coproduct `comul` obeys both the length-`L` letter formula and the unblocked length-1 letter
   formula (`ofWordSpan_comul_singleLetter`).
2. `CompleteZipperFusionFamily.boundaryStarOfWordGauge` constructs a `PreBialgebraBoundaryStar`
   from length-1 blockwise physical-adjoint gauge relations, swapping both length-1 and length-`L`
   letters.

## References

* Molnár et al., arXiv:2204.05940v1, Definitions 3.1, 4.1, and 5.8; Section 4; Proposition 5.4.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B, lines 2463--2466.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker TensorProduct
open WithConv

noncomputable section

namespace MPOTensor

namespace CompleteZipperFusionFamily

/-! ### Complete zipper fusion family and boundary star from length-`L` spanning -/

section OfWordSpan

variable {r d L : ℕ} {D : Fin r → ℕ}
variable {T : ∀ c : Fin r, MPOTensor d (D c)} {N : Fin r → Fin r → Fin r → ℕ}

private theorem isInjective_blockOp_of_wordTupleSpanTop
    (hSpan : MPSTensor.WordTupleSpanTop T L) (c : Fin r) :
    Kraus.IsInjective ((T c).blockOp L) := by
  classical
  unfold Kraus.IsInjective
  apply top_unique
  intro X _
  let Xc : ∀ b : Fin r, Matrix (Fin (D b)) (Fin (D b)) ℂ :=
    fun b ↦ if h : b = c then h ▸ X else 0
  have hXc : Xc ∈ Submodule.span ℂ (Set.range (MPSTensor.wordTuple T L)) := by
    rw [hSpan]; exact Submodule.mem_top
  have hcomp : Xc c ∈ Submodule.span ℂ (Set.range ((T c).blockOp L)) :=
    Submodule.span_induction
      (p := fun Y _ ↦ Y c ∈ Submodule.span ℂ (Set.range ((T c).blockOp L)))
      (fun _ hY ↦ by
        obtain ⟨w, rfl⟩ := hY
        exact Submodule.subset_span ⟨(fun t ↦ (w t).1, fun t ↦ (w t).2), rfl⟩)
      (Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      (fun a _ _ h₁ ↦ Submodule.smul_mem _ a h₁)
      hXc
  simpa [Xc] using hcomp

theorem exists_blockOp_leftInverse_of_wordTupleSpanTop
    (hSpan : MPSTensor.WordTupleSpanTop T L) :
    ∃ K : Matrix ((c : Fin r) × (Fin (D c) × Fin (D c)))
        ((Fin L → Fin d) × (Fin L → Fin d)) ℂ,
      ∀ (c b : Fin r) (x y : Fin (D c)) (x' y' : Fin (D b)),
        (∑ u : Fin L → Fin d, ∑ v : Fin L → Fin d,
            K ⟨c, x, y⟩ (u, v) * (T b).blockOp L (u, v) x' y') =
          if h : c = b then
            if _ : h ▸ x = x' then if _ : h ▸ y = y' then 1 else 0 else 0
          else 0 := by
  classical
  let target (c : Fin r) (x y : Fin (D c)) :
      ∀ b : Fin r, Matrix (Fin (D b)) (Fin (D b)) ℂ :=
    fun b x' y' ↦
      if h : c = b then
        if _ : h ▸ x = x' then if _ : h ▸ y = y' then 1 else 0 else 0
      else 0
  have hcoeff (c : Fin r) (x y : Fin (D c)) :
      ∃ coeff : (Fin L → Fin d × Fin d) → ℂ,
        ∑ w, coeff w • MPSTensor.wordTuple T L w = target c x y :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hSpan ▸ Submodule.mem_top)
  choose coeff hcoeff_eq using hcoeff
  let e := (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ Fin d) (fun _ ↦ Fin d)).symm
  refine ⟨fun z uv ↦ coeff z.fst z.snd.1 z.snd.2 (e uv), fun c b x y x' y' ↦ ?_⟩
  have hprod :
      (∑ u : Fin L → Fin d, ∑ v : Fin L → Fin d,
          coeff c x y (e (u, v)) * (T b).blockOp L (u, v) x' y') =
        ∑ uv : (Fin L → Fin d) × (Fin L → Fin d),
          coeff c x y (e uv) * (T b).blockOp L uv x' y' :=
    (Fintype.sum_prod_type
      (fun uv : (Fin L → Fin d) × (Fin L → Fin d) ↦
        coeff c x y (e uv) * (T b).blockOp L uv x' y')).symm
  change (∑ u : Fin L → Fin d, ∑ v : Fin L → Fin d,
      coeff c x y (e (u, v)) * (T b).blockOp L (u, v) x' y') = _
  rw [hprod]
  have hsum :
      (∑ uv : (Fin L → Fin d) × (Fin L → Fin d),
          coeff c x y (e uv) * (T b).blockOp L uv x' y') =
        ∑ w : Fin L → Fin d × Fin d,
          coeff c x y w * MPSTensor.wordTuple T L w b x' y' :=
    Equiv.sum_comp e (fun w ↦ coeff c x y w * MPSTensor.wordTuple T L w b x' y')
  rw [hsum]
  have hentry := congrArg (fun M ↦ M b x' y') (hcoeff_eq c x y)
  simpa [target, Matrix.sum_apply, Matrix.smul_apply] using hentry

/-- Construct the `L`-blocked `CompleteZipperFusionFamily` on `Fin L → Fin d` from
exact length-1 biorthogonal fusion maps `(V, W)` and simultaneous length-`L`
word spanning (`WordTupleSpanTop T L`).
Source: GLM23 Appendix A; arXiv:1511.08090, lines 181--200 and 269--277. -/
@[reducible] def ofWordSpan (hL : 0 < L) (hD : ∀ c, 0 < D c)
    (V : ∀ a b c, Fin (N a b c) → Matrix (Fin (D c)) (Fin (D a * D b)) ℂ)
    (W : ∀ a b c, Fin (N a b c) → Matrix (Fin (D a * D b)) (Fin (D c)) ℂ)
    (hVW : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (T a) (T b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ T q.fst)
        (fun q ↦ V a b q.fst q.snd) (fun q ↦ W a b q.fst q.snd))
    (hSpan : MPSTensor.WordTupleSpanTop T L) :
    CompleteZipperFusionFamily (Fin r) (Fin L → Fin d) :=
  CompleteZipperFusionFamily.ofBiorthogonal hD
    (by exact isInjective_blockOp_of_wordTupleSpanTop hSpan) V W
    (fun a b ↦ (hVW a b).ofWords
      (fun I : (Fin L → Fin d) × (Fin L → Fin d) ↦ List.ofFn fun t ↦ (I.1 t, I.2 t))
      (fun _ ↦ mt List.ofFn_eq_nil_iff.1 hL.ne')
      (fun I ↦ by rw [← blockOp_mulTensor]; rfl)
      (fun _ _ ↦ rfl))
    (exists_blockOp_leftInverse_of_wordTupleSpanTop hSpan).choose
    (exists_blockOp_leftInverse_of_wordTupleSpanTop hSpan).choose_spec

/-- The fusion coproduct of `ofWordSpan` still obeys the unblocked length-1
letter formula `Δ((T_c^{ik})_c) = ∑_j (T_c^{ij})_c ⊗ (T_c^{jk})_c`. -/
theorem ofWordSpan_comul_singleLetter (hL : 0 < L) (hD : ∀ c, 0 < D c)
    (V : ∀ a b c, Fin (N a b c) → Matrix (Fin (D c)) (Fin (D a * D b)) ℂ)
    (W : ∀ a b c, Fin (N a b c) → Matrix (Fin (D a * D b)) (Fin (D c)) ℂ)
    (hVW : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (T a) (T b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ T q.fst)
        (fun q ↦ V a b q.fst q.snd) (fun q ↦ W a b q.fst q.snd))
    (hSpan : MPSTensor.WordTupleSpanTop T L) (i k : Fin d) :
    (ofWordSpan hL hD V W hVW hSpan).comul (fun c ↦ T c (i, k)) =
      ∑ j : Fin d, (fun c ↦ T c (i, j)) ⊗ₜ[ℂ] (fun c ↦ T c (j, k)) := by
  let Fus := ofWordSpan hL hD V W hVW hSpan
  apply Fus.tensorPairEquiv.injective
  funext a b
  rw [tensorPairEquiv_comul, map_sum]
  simp only [Finset.sum_apply, tensorPairEquiv_tmul]
  exact (pairLetter_eq_biorthogonalSynthesis_mul (hVW a b) i k).symm

/-- The conjugate-linear map of block matrices given by complex conjugation, the duality of labels
and the gauges `G` and `H`. -/
def wordBoundaryGaugeSemilinear {D : Fin r → ℕ}
    (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (D (dual c))) (Fin (D c)) ℂ) :
    (∀ c : Fin r, Matrix (Fin (D c)) (Fin (D c)) ℂ) →ₛₗ[starRingEnd ℂ]
      (∀ c : Fin r, Matrix (Fin (D c)) (Fin (D c)) ℂ) where
  toFun X c :=
    (G c).map (starRingEnd ℂ) * (X (dual c)).map (starRingEnd ℂ) * (H c).map (starRingEnd ℂ)
  map_add' _ _ := by funext c; simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by
    funext c; ext x y
    simp only [Pi.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      smul_eq_mul, map_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem wordBoundaryGaugeSemilinear_mul {D : Fin r → ℕ}
    (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (D (dual c))) (Fin (D c)) ℂ)
    (hHG : ∀ c, H c * G c = 1)
    (X Y : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D c)) ℂ) :
    wordBoundaryGaugeSemilinear dual G H (X * Y) =
      wordBoundaryGaugeSemilinear dual G H X * wordBoundaryGaugeSemilinear dual G H Y := by
  funext c
  change (G c).map (starRingEnd ℂ) * (X (dual c) * Y (dual c)).map (starRingEnd ℂ) *
      (H c).map (starRingEnd ℂ) =
    ((G c).map (starRingEnd ℂ) * (X (dual c)).map (starRingEnd ℂ) *
      (H c).map (starRingEnd ℂ)) *
    ((G c).map (starRingEnd ℂ) * (Y (dual c)).map (starRingEnd ℂ) *
      (H c).map (starRingEnd ℂ))
  have hHG' : (H c).map (starRingEnd ℂ) * (G c).map (starRingEnd ℂ) = 1 := by
    rw [← Matrix.map_mul, hHG c, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
  rw [Matrix.map_mul]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((H c).map (starRingEnd ℂ)), hHG', Matrix.one_mul]

private theorem wordBoundaryGaugeSemilinear_singleLetter
    (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (D (dual c))) (Fin (D c)) ℂ)
    (hAdj : ∀ c i k,
      physicalAdjointTensor (T c) (i, k) = G c * T (dual c) (i, k) * H c)
    (i k : Fin d) :
    wordBoundaryGaugeSemilinear dual G H (fun c ↦ T c (i, k)) = fun c ↦ T c (k, i) := by
  funext c
  change (G c).map (starRingEnd ℂ) * (T (dual c) (i, k)).map (starRingEnd ℂ) *
      (H c).map (starRingEnd ℂ) = T c (k, i)
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← hAdj c i k]
  ext x y; simp [physicalAdjointTensor_apply]

private theorem wordBoundaryGaugeSemilinear_blockOp
    (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (D (dual c))) (Fin (D c)) ℂ)
    (hHG : ∀ c, H c * G c = 1)
    (hAdj : ∀ c i k,
      physicalAdjointTensor (T c) (i, k) = G c * T (dual c) (i, k) * H c)
    {n : ℕ} (hn : 0 < n) (u v : Fin n → Fin d) :
    wordBoundaryGaugeSemilinear dual G H (fun c ↦ (T c).blockOp n (u, v)) =
      fun c ↦ (T c).blockOp n (v, u) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero =>
    simpa [MPTensor.blockOp_one] using
      wordBoundaryGaugeSemilinear_singleLetter dual G H hAdj (u 0) (v 0)
  | succ m ih =>
    have hsplit : (fun c ↦ (T c).blockOp (m + 2) (u, v)) =
        (fun c ↦ T c (u 0, v 0)) *
          (fun c ↦ (T c).blockOp (m + 1) (u ∘ Fin.succ, v ∘ Fin.succ)) :=
      funext fun c ↦ MPTensor.blockOp_succ_apply (T c) (m + 1) u v
    have hsplit' : (fun c ↦ (T c).blockOp (m + 2) (v, u)) =
        (fun c ↦ T c (v 0, u 0)) *
          (fun c ↦ (T c).blockOp (m + 1) (v ∘ Fin.succ, u ∘ Fin.succ)) :=
      funext fun c ↦ MPTensor.blockOp_succ_apply (T c) (m + 1) v u
    rw [hsplit, hsplit', wordBoundaryGaugeSemilinear_mul dual G H hHG,
      wordBoundaryGaugeSemilinear_singleLetter dual G H hAdj (u 0) (v 0),
      ih (u ∘ Fin.succ) (v ∘ Fin.succ)]

section BoundaryStarOfWordGauge

variable (hL : 0 < L) (hD : ∀ c, 0 < D c)
variable (V : ∀ a b c, Fin (N a b c) → Matrix (Fin (D c)) (Fin (D a * D b)) ℂ)
variable (W : ∀ a b c, Fin (N a b c) → Matrix (Fin (D a * D b)) (Fin (D c)) ℂ)
variable (hVW : ∀ a b,
  MPSTensor.IsBiorthogonalDecomposition (mulTensor (T a) (T b))
    (fun q : (c : Fin r) × Fin (N a b c) ↦ T q.fst)
    (fun q ↦ V a b q.fst q.snd) (fun q ↦ W a b q.fst q.snd))
variable (hSpan : MPSTensor.WordTupleSpanTop T L)
variable (ε : (ofWordSpan hL hD V W hVW hSpan).BoundarySpace →ₗ[ℂ] ℂ)
variable (hε_l : ∀ u v : Fin L → Fin d,
  (∑ w, ε ((ofWordSpan hL hD V W hVW hSpan).letter u w) •
    (ofWordSpan hL hD V W hVW hSpan).letter w v) =
    (ofWordSpan hL hD V W hVW hSpan).letter u v)
variable (hε_r : ∀ u v : Fin L → Fin d,
  (∑ w, ε ((ofWordSpan hL hD V W hVW hSpan).letter w v) •
    (ofWordSpan hL hD V W hVW hSpan).letter u w) =
    (ofWordSpan hL hD V W hVW hSpan).letter u v)
variable (dual : Fin r → Fin r)
variable (G : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D (dual c))) ℂ)
variable (H : ∀ c : Fin r, Matrix (Fin (D (dual c))) (Fin (D c)) ℂ)
variable (hHG : ∀ c, H c * G c = 1)
variable (hAdj : ∀ c i k,
  physicalAdjointTensor (T c) (i, k) = G c * T (dual c) (i, k) * H c)

/-- Construct a `PreBialgebraBoundaryStar` on `(ofWordSpan ...).WordBoundaryPreBialgebra`
from length-1 blockwise physical-adjoint gauge relations. -/
def boundaryStarOfWordGauge :
    PreBialgebraBoundaryStar
      ((ofWordSpan hL hD V W hVW hSpan).WordBoundaryPreBialgebra ε hε_l hε_r) :=
  (ofWordSpan hL hD V W hVW hSpan).boundaryStarOfWordLetter ε hε_l hε_r
    (wordBoundaryGaugeSemilinear dual G H)
    (by exact wordBoundaryGaugeSemilinear_mul dual G H hHG)
    (by exact wordBoundaryGaugeSemilinear_blockOp dual G H hHG hAdj hL)

/-- `boundaryStarOfWordGauge` swaps unblocked length-1 letters. -/
theorem boundaryStarOfWordGauge_singleLetter (i k : Fin d) :
    (boundaryStarOfWordGauge hL hD V W hVW hSpan ε hε_l hε_r dual G H hHG hAdj).equiv
        (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k)) =
      WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (k, i) :=
  wordBoundaryGaugeSemilinear_singleLetter dual G H hAdj i k

/-- `boundaryStarOfWordGauge` swaps tagged length-`L` letters. -/
theorem boundaryStarOfWordGauge_wordLetter (u v : Fin L → Fin d) :
    (boundaryStarOfWordGauge hL hD V W hVW hSpan ε hε_l hε_r dual G H hHG hAdj).equiv
        (WordBoundaryPreBialgebra.letter u v) =
      WordBoundaryPreBialgebra.letter v u :=
  wordBoundaryGaugeSemilinear_blockOp dual G H hHG hAdj hL u v

end BoundaryStarOfWordGauge

end OfWordSpan

end CompleteZipperFusionFamily

end MPOTensor
