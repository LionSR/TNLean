/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.Twirl.ComplementaryWeylTwirl
import Mathlib.Algebra.Central.Basic
import TNLean.QCA.QuasiLocal.DisjointSupport
import TNLean.QCA.QuasiLocal.SingletonGeneration

/-!
# Exact finite support from outside commutation

A quasi-local observable belongs to the algebra of a finite region exactly when it commutes with
all observables supported in finite regions disjoint from it. The reverse implication uses finite
Weyl averaging on the complementary tensor factor and closedness of the finite-region image.
At the empty region, this characterization implies that every central observable is a unique
complex scalar multiple of the identity.

This is UHF-algebra infrastructure used by the QCA development. It is not a theorem stated in the
MPU paper or by Schumacher--Werner.

It also contains the following results.

* `SpinChain.QuasiLocalSupportedIn.inter`: intersection of finite supports.
-/

section QuasiLocalCommutant

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Kronecker
open Matrix

namespace SpinChain

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

private lemma reindex_one_kronecker_eq_localInclusion_sdiff {α : Type*} [Fintype α] [DecidableEq α]
    {Λ Δ : Finset ℤ} (h : Λ ⊆ Δ) (B : LocalAlgebra α (Δ \ Λ)) :
    Matrix.reindex (Config.splitEquiv h).symm (Config.splitEquiv h).symm
      ((1 : Matrix (Config α Λ) (Config α Λ) ℂ) ⊗ₖ B) =
      localInclusion (α := α) (Finset.sdiff_subset : Δ \ Λ ⊆ Δ) B := by
  ext x y
  rw [localInclusion_apply]
  change (if (Config.splitEquiv h x).1 = (Config.splitEquiv h y).1 then 1 else 0) *
      B (Config.splitEquiv h x).2 (Config.splitEquiv h y).2 =
    B (Config.restrict Finset.sdiff_subset x) (Config.restrict Finset.sdiff_subset y) *
      if (Config.splitEquiv Finset.sdiff_subset x).2 =
        (Config.splitEquiv Finset.sdiff_subset y).2 then 1 else 0
  have hrx : Config.restrict (Finset.sdiff_subset : Δ \ Λ ⊆ Δ) x =
      (Config.splitEquiv h x).2 := by
    funext i
    rfl
  have hry : Config.restrict (Finset.sdiff_subset : Δ \ Λ ⊆ Δ) y =
      (Config.splitEquiv h y).2 := by
    funext i
    rfl
  rw [hrx, hry, mul_comm]
  have hp : (Config.splitEquiv h x).1 = (Config.splitEquiv h y).1 ↔
      (Config.splitEquiv (Finset.sdiff_subset : Δ \ Λ ⊆ Δ) x).2 =
        (Config.splitEquiv Finset.sdiff_subset y).2 := by
    constructor
    · intro hxy
      funext i
      by_cases hi : (i : ℤ) ∈ Λ
      · exact congrFun hxy ⟨i, hi⟩
      · exact False.elim ((Finset.mem_sdiff.mp i.2).2 <|
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp i.2).1, hi⟩)
    · intro hxy
      funext i
      exact congrFun hxy ⟨i, Finset.mem_sdiff.mpr ⟨h i.2,
        fun hi ↦ (Finset.mem_sdiff.mp hi).2 i.2⟩⟩
  exact congrArg (fun z : ℂ => B (Config.splitEquiv h x).2 (Config.splitEquiv h y).2 * z)
    (if_congr hp rfl rfl)

private lemma reindex_kronecker_one_eq_localInclusion {α : Type*} [Fintype α] [DecidableEq α]
    {Λ Δ : Finset ℤ} (h : Λ ⊆ Δ) (B : LocalAlgebra α Λ) :
    Matrix.reindex (Config.splitEquiv h).symm (Config.splitEquiv h).symm
      (B ⊗ₖ (1 : Matrix (Config α (Δ \ Λ)) (Config α (Δ \ Λ)) ℂ)) =
      localInclusion (α := α) h B := by
  ext x y
  rw [localInclusion_apply]
  change B (Config.restrict h x) (Config.restrict h y) *
      (if (Config.splitEquiv h x).2 = (Config.splitEquiv h y).2 then 1 else 0) =
    B (Config.restrict h x) (Config.restrict h y) *
      if (Config.splitEquiv h x).2 = (Config.splitEquiv h y).2 then 1 else 0
  rfl

/-- A quasi-local observable has exact support in a finite region if and only if it commutes with
all observables supported in finite regions disjoint from that region.

This is standard UHF-algebra infrastructure. It is not stated in arXiv:1703.09188 or in
Schumacher--Werner, quant-ph/0405174. -/
theorem quasiLocalSupportedIn_iff_commute_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (x : QuasiLocalAlgebra α) (Λ : Finset ℤ) :
    QuasiLocalSupportedIn x Λ ↔
      ∀ Γ, Disjoint Γ Λ → ∀ y, QuasiLocalSupportedIn y Γ → Commute x y := by
  constructor
  · intro hx Γ hΓΛ y hy
    exact hx.commute_of_disjoint hy hΓΛ.symm
  · intro hout
    change x ∈ Set.range (quasiLocalObservable α Λ)
    have hclosed : IsClosed (Set.range (quasiLocalObservable α Λ)) :=
      (quasiLocalObservable_isometry α Λ).isClosedEmbedding.isClosed_range
    rw [← hclosed.closure_eq]
    apply Metric.mem_closure_iff.2
    intro ε hε
    obtain ⟨z, hz, hxz⟩ :=
      (dense_iUnion_range_quasiLocalObservable α).exists_dist_lt x hε
    simp only [Set.mem_iUnion] at hz
    obtain ⟨Γ, A, rfl⟩ := hz
    let Δ := Γ ∪ Λ
    have hΓΔ : Γ ⊆ Δ := Finset.subset_union_left
    have hΛΔ : Λ ⊆ Δ := Finset.subset_union_right
    let M : LocalAlgebra α Δ := localInclusion hΓΔ A
    let S := Config α Λ
    let C := Config α (Δ \ Λ)
    let dC := Fintype.card C
    let : NeZero dC := ⟨by simp [dC, Fintype.card_ne_zero (α := C)]⟩
    let eC : C ≃ ZMod dC := (Fintype.equivFin C).trans (ZMod.finEquiv dC).toEquiv
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / dC)
    have hζ : IsPrimitiveRoot ζ dC := Complex.isPrimitiveRoot_exp dC (NeZero.ne dC)
    let e : Config α Δ ≃ S × C := Config.splitEquiv hΛΔ
    let Msplit : Matrix (S × C) (S × C) ℂ :=
      Matrix.reindex e e (CStarMatrix.ofMatrix.symm M)
    let Tsplit : Matrix (S × C) (S × C) ℂ := Matrix.complementaryWeylTwirl eC ζ Msplit
    let T : LocalAlgebra α Δ := CStarMatrix.ofMatrix (Matrix.reindex e.symm e.symm Tsplit)
    let B : LocalAlgebra α Λ := (dC : ℂ)⁻¹ • Matrix.partialTraceRight Msplit
    have hT : T = localInclusion hΛΔ B := by
      dsimp only [T, Tsplit, B]
      rw [Matrix.complementaryWeylTwirl_eq_smul_partialTraceRight_kronecker_one eC hζ]
      exact reindex_kronecker_one_eq_localInclusion hΛΔ _
    refine ⟨quasiLocalObservable α Λ B, ⟨B, rfl⟩, ?_⟩
    rw [← quasiLocalObservable_localInclusion α hΛΔ B, ← hT]
    -- The Weyl average stays within the original approximation error because every
    -- complementary conjugation fixes `x`.
    let W (a b : ZMod dC) : LocalAlgebra α (Δ \ Λ) :=
      Matrix.reindexedWeyl eC ζ a b
    let U (a b : ZMod dC) : LocalAlgebra α Δ :=
      CStarMatrix.ofMatrix (Matrix.reindex e.symm e.symm
        ((1 : Matrix S S ℂ) ⊗ₖ Matrix.reindexedWeyl eC ζ a b))
    have hUlocal (a b : ZMod dC) :
        U a b = localInclusion (Finset.sdiff_subset : Δ \ Λ ⊆ Δ) (W a b) := by
      exact reindex_one_kronecker_eq_localInclusion_sdiff hΛΔ _
    have hWunitary (a b : ZMod dC) : W a b ∈ unitary (LocalAlgebra α (Δ \ Λ)) := by
      exact Matrix.reindex_mem_unitaryGroup eC.symm _ (Matrix.weyl_mem_unitary hζ a b)
    have hUunitary (a b : ZMod dC) :
        quasiLocalObservable α Δ (U a b) ∈ unitary (QuasiLocalAlgebra α) := by
      have hWu := hWunitary a b
      rw [Unitary.mem_iff] at hWu ⊢
      rw [hUlocal, quasiLocalObservable_localInclusion α
        (Finset.sdiff_subset : Δ \ Λ ⊆ Δ)]
      constructor
      · rw [← map_star, ← map_mul, hWu.1, map_one]
      · rw [← map_star, ← map_mul, hWu.2, map_one]
    have hUfix (a b : ZMod dC) :
        quasiLocalObservable α Δ (U a b) * x * star (quasiLocalObservable α Δ (U a b)) = x := by
      have hcomm := hout (Δ \ Λ) Finset.sdiff_disjoint
        (quasiLocalObservable α (Δ \ Λ) (W a b))
        (QuasiLocalSupportedIn.quasiLocalObservable (W a b))
      rw [hUlocal, quasiLocalObservable_localInclusion α
        (Finset.sdiff_subset : Δ \ Λ ⊆ Δ)]
      calc
        _ = x * quasiLocalObservable α (Δ \ Λ) (W a b) *
            star (quasiLocalObservable α (Δ \ Λ) (W a b)) := by rw [hcomm.eq.symm]
        _ = x * (quasiLocalObservable α (Δ \ Λ) (W a b) *
            star (quasiLocalObservable α (Δ \ Λ) (W a b))) := by rw [mul_assoc]
        _ = x := by
          have hunit := hUunitary a b
          rw [hUlocal, quasiLocalObservable_localInclusion α
            (Finset.sdiff_subset : Δ \ Λ ⊆ Δ)] at hunit
          rw [(Unitary.mem_iff.mp hunit).2, mul_one]
    have hUnorm (a b : ZMod dC) : ‖quasiLocalObservable α Δ (U a b)‖ = 1 := by
      rw [norm_quasiLocalObservable, hUlocal, localInclusion_norm]
      exact CStarRing.norm_of_mem_unitary (hWunitary a b)
    have hterm (a b : ZMod dC) :
        ‖quasiLocalObservable α Δ (U a b * M * star (U a b)) - x‖ ≤
          ‖quasiLocalObservable α Δ M - x‖ := by
      have heq : quasiLocalObservable α Δ (U a b * M * star (U a b)) - x =
          quasiLocalObservable α Δ (U a b) *
            (quasiLocalObservable α Δ M - x) *
              star (quasiLocalObservable α Δ (U a b)) := by
        rw [map_mul, map_mul, map_star, mul_sub, sub_mul, hUfix]
      rw [heq]
      calc
        _ ≤ ‖quasiLocalObservable α Δ (U a b)‖ *
              ‖quasiLocalObservable α Δ M - x‖ *
                ‖star (quasiLocalObservable α Δ (U a b))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (norm_mul_le _ _) (norm_nonneg _))
        _ = _ := by rw [hUnorm, norm_star, hUnorm, one_mul, mul_one]
    have havg : quasiLocalObservable α Δ T - x =
        ((dC : ℂ) ^ 2)⁻¹ • ∑ a : ZMod dC, ∑ b : ZMod dC,
          (quasiLocalObservable α Δ (U a b * M * star (U a b)) - x) := by
      dsimp only [T, Tsplit, Matrix.complementaryWeylTwirl, Msplit]
      let K (a b : ZMod dC) : Matrix (S × C) (S × C) ℂ :=
        (1 : Matrix S S ℂ) ⊗ₖ Matrix.reindexedWeyl eC ζ a b
      have hreindex (a b : ZMod dC) :
          CStarMatrix.ofMatrixStarAlgEquiv ((Matrix.reindexAlgEquiv ℂ ℂ e.symm)
              (K a b * Matrix.reindex e e (CStarMatrix.ofMatrix.symm M) *
                (K a b)ᴴ)) =
            U a b * M * star (U a b) := by
        apply CStarMatrix.ofMatrix.injective
        change (Matrix.reindexAlgEquiv ℂ ℂ e.symm)
              (K a b * Matrix.reindex e e (CStarMatrix.ofMatrix.symm M) * (K a b)ᴴ) =
            Matrix.reindex e.symm e.symm (K a b) * CStarMatrix.ofMatrix.symm M *
              (Matrix.reindex e.symm e.symm (K a b))ᴴ
        rw [map_mul, map_mul]
        change Matrix.reindex e.symm e.symm (K a b) *
              Matrix.reindex e.symm e.symm
                (Matrix.reindex e e (CStarMatrix.ofMatrix.symm M)) *
              Matrix.reindex e.symm e.symm (K a b)ᴴ = _
        have hinv : Matrix.reindex e.symm e.symm
            (Matrix.reindex e e (CStarMatrix.ofMatrix.symm M)) =
              CStarMatrix.ofMatrix.symm M :=
          (Matrix.reindex e e).symm_apply_apply (CStarMatrix.ofMatrix.symm M)
        rw [hinv]
        congr 1
      have hlocalavg :
          CStarMatrix.ofMatrix (Matrix.reindex e.symm e.symm
            (((dC : ℂ) ^ 2)⁻¹ • ∑ a : ZMod dC, ∑ b : ZMod dC,
              K a b * Matrix.reindex e e (CStarMatrix.ofMatrix.symm M) * (K a b)ᴴ)) =
            ((dC : ℂ) ^ 2)⁻¹ • ∑ a : ZMod dC, ∑ b : ZMod dC,
              (U a b * M * star (U a b)) := by
        change CStarMatrix.ofMatrixStarAlgEquiv
            ((Matrix.reindexAlgEquiv ℂ ℂ e.symm)
              (((dC : ℂ) ^ 2)⁻¹ • ∑ a : ZMod dC, ∑ b : ZMod dC,
                K a b * Matrix.reindex e e (CStarMatrix.ofMatrix.symm M) * (K a b)ᴴ)) = _
        simp only [map_smul, map_sum]
        simp_rw [hreindex]
      rw [hlocalavg, map_smul]
      simp only [map_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ZMod.card, smul_sub]
      rw [← Nat.cast_smul_eq_nsmul ℂ dC, ← Nat.cast_smul_eq_nsmul ℂ dC,
        smul_smul, smul_smul]
      have hdC : (dC : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne dC
      congr 1
      field_simp
      simp
    have hdist : dist x (quasiLocalObservable α Δ T) ≤
        dist x (quasiLocalObservable α Δ M) := by
      rw [dist_comm, dist_eq_norm, dist_eq_norm, havg, norm_smul]
      calc
        _ ≤ ‖((dC : ℂ) ^ 2)⁻¹‖ *
            ∑ _a : ZMod dC, ∑ _b : ZMod dC, ‖quasiLocalObservable α Δ M - x‖ := by
          gcongr
          exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a _ =>
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun b _ => hterm a b
        _ = _ := by
          simp only [norm_inv, norm_pow, Complex.norm_natCast, Finset.sum_const,
            Finset.card_univ, ZMod.card, nsmul_eq_mul]
          have hdC : (dC : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne dC
          field_simp
          exact norm_sub_rev _ _
    exact hdist.trans_lt (by
      rw [quasiLocalObservable_localInclusion α hΓΔ A]
      exact hxz)

/-- If a quasi-local observable on a homogeneous spin chain commutes with every embedded
finite-region observable, then it is a unique complex scalar multiple of the identity.

This supplies the scalar-center fact invoked in GNVW, arXiv:0910.3675v2, lines 1276--1282
(specifically line 1279), for the homogeneous quasi-local algebra of arXiv:1703.09188,
lines 2292--2298. Schumacher--Werner, quant-ph/0405174, lines 263--285, give the corresponding
homogeneous norm-completed construction. The scalar-center conclusion is not stated separately in
these sources. -/
theorem existsUnique_eq_smul_one_of_commute_quasiLocalObservable {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] (z : QuasiLocalAlgebra α)
    (hz : ∀ (Γ : Finset ℤ) (A : LocalAlgebra α Γ),
      Commute z (quasiLocalObservable α Γ A)) :
    ∃! c : ℂ, z = c • 1 := by
  have hz_empty : QuasiLocalSupportedIn z ∅ := by
    rw [quasiLocalSupportedIn_iff_commute_disjoint]
    intro Γ _ y hy
    obtain ⟨A, rfl⟩ := hy
    exact hz Γ A
  obtain ⟨A, hA⟩ := QuasiLocalSupportedIn.iff_exists.mp hz_empty
  obtain ⟨c, hAc⟩ : ∃ c : ℂ, A = c • (1 : LocalAlgebra α ∅) := by
    let _ : Unique (Config α ∅) := by
      change Unique ((↥(∅ : Finset ℤ)) → α)
      infer_instance
    let _ : Fintype (Config α ∅) := Unique.fintype
    let e : ℂ ≃⋆ₐ[ℂ] LocalAlgebra α ∅ := CStarMatrix.toOneByOne (Config α ∅) ℂ ℂ
    let c := e.symm A
    refine ⟨c, ?_⟩
    calc
      A = e (e.symm A) := (e.apply_symm_apply A).symm
      _ = e (c • (1 : ℂ)) := by simp [c]
      _ = c • (1 : LocalAlgebra α ∅) := by rw [map_smul, map_one]
  refine ⟨c, ?_, ?_⟩
  · rw [← hA, hAc, map_smul, map_one]
  · intro c' hc'
    have hlocal : c' • (1 : LocalAlgebra α ∅) = c • 1 := by
      apply quasiLocalObservable_injective α ∅
      simp only [map_smul, map_one]
      rw [← hc', ← hA, hAc, map_smul, map_one]
    let i : Config α ∅ := Classical.arbitrary _
    have hentry := congrFun (congrFun hlocal i) i
    simpa using hentry

/-- Every central observable of the homogeneous quasi-local spin-chain algebra is a unique complex
scalar multiple of the identity.

This is the homogeneous scalar-center fact invoked at GNVW, arXiv:0910.3675v2,
lines 1276--1282 (specifically line 1279). GNVW cites the fact as known; it is not stated in the
homogeneous QCA appendix of arXiv:1703.09188, lines 2292--2298. -/
theorem existsUnique_eq_smul_one_of_commute {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (z : QuasiLocalAlgebra α) (hz : ∀ a, Commute z a) :
    ∃! c : ℂ, z = c • 1 :=
  existsUnique_eq_smul_one_of_commute_quasiLocalObservable z fun Γ A ↦
    hz (quasiLocalObservable α Γ A)

/-- The homogeneous quasi-local spin-chain algebra is central over ℂ in Mathlib's sense.

This is the canonical `Algebra.IsCentral` formulation of the scalar-center fact invoked at GNVW,
arXiv:0910.3675v2, line 1279, for the homogeneous norm completion defined in arXiv:1703.09188,
lines 2292--2298. It does not assert the site-dependent GNVW statement. -/
instance instIsCentralQuasiLocalAlgebra (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    Algebra.IsCentral ℂ (QuasiLocalAlgebra α) where
  out := by
    intro z hz
    rw [Algebra.mem_bot]
    have hcomm : ∀ a, Commute z a := by
      intro a
      rw [commute_iff_eq]
      exact (Subalgebra.mem_center_iff.mp hz a).symm
    obtain ⟨c, hc, _⟩ := existsUnique_eq_smul_one_of_commute z hcomm
    refine ⟨c, ?_⟩
    simpa only [Algebra.algebraMap_eq_smul_one] using hc.symm

/-- The center of the homogeneous quasi-local spin-chain algebra is its scalar subalgebra.

This is the center-subalgebra formulation of the scalar-center fact invoked at GNVW,
arXiv:0910.3675v2, line 1279, for the homogeneous norm completion defined in arXiv:1703.09188,
lines 2292--2298. It does not assert the site-dependent GNVW statement. -/
@[simp]
theorem quasiLocalAlgebra_center_eq_bot (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    Subalgebra.center ℂ (QuasiLocalAlgebra α) = ⊥ :=
  Algebra.IsCentral.center_eq_bot ℂ (QuasiLocalAlgebra α)

end SpinChain

end QuasiLocalCommutant

section SupportIntersection

/-!
## Intersection of finite supports

An observable supported on two finite regions is supported on their
intersection. The existing outside-commutant characterization and finite
one-site generation prove this directly, without another tensor-factor
presentation or another support predicate.

Source context: Schumacher–Werner, quant-ph/0405174, local observable
algebras and commutation on disjoint regions; arXiv:1703.09188,
Appendix lines 2285–2306.
-/

namespace SpinChain

/-- Finite support is preserved by intersection. Source context:
arXiv:1703.09188, Appendix, lines 2285–2306. -/
theorem QuasiLocalSupportedIn.inter {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {X : QuasiLocalAlgebra α} {Λ Γ : Finset ℤ}
    (hΛ : QuasiLocalSupportedIn X Λ) (hΓ : QuasiLocalSupportedIn X Γ) :
    QuasiLocalSupportedIn X (Λ ∩ Γ) := by
  classical
  rw [quasiLocalSupportedIn_iff_commute_disjoint]
  intro Δ hΔ Y hY
  obtain ⟨B, rfl⟩ := hY
  change Commute X (algebraicToQuasiLocal α (localObservable α Δ B))
  apply commute_map_localObservable_of_singletons (algebraicToQuasiLocal α) Δ X ?_ B
  intro x hx C
  have hout : x ∉ Λ ∨ x ∉ Γ := by
    by_contra h
    push Not at h
    exact Finset.disjoint_left.mp hΔ hx (Finset.mem_inter.mpr h)
  rcases hout with hxΛ | hxΓ
  · have hdisjoint : Disjoint ({x} : Finset ℤ) Λ := by simpa using hxΛ
    have h := (quasiLocalSupportedIn_iff_commute_disjoint X Λ).mp hΛ
      {x} hdisjoint (SpinChain.quasiLocalObservable α {x} C) ⟨C, rfl⟩
    exact h
  · have hdisjoint : Disjoint ({x} : Finset ℤ) Γ := by simpa using hxΓ
    have h := (quasiLocalSupportedIn_iff_commute_disjoint X Γ).mp hΓ
      {x} hdisjoint (SpinChain.quasiLocalObservable α {x} C) ⟨C, rfl⟩
    exact h

end SpinChain

end SupportIntersection
