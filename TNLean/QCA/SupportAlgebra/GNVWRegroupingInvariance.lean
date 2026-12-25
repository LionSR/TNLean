/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.SupportAlgebra.GNVWRegroupingEquiv
public import TNLean.QCA.Automorphism.BlockingQCA
import TNLean.QCA.Automorphism.NearestNeighborBlocking
import QICLean.Algebra.MatrixAlgebra.SkolemNoether

/-!
# Arbitrary regrouping invariance and multi-blocking uniqueness of the GNVW index

Proves one-site shift invariance, arbitrary strictly increasing regrouping invariance, uniform
\(L\)-blocking invariance, and multi-blocking uniqueness of the GNVW index.

## References

* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Section 7.2, lines 1317--1346.
* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2308--2334.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker
open SpinSystem hiding LocalAlgebra AlgebraicLocalAlgebra QuasiLocalAlgebra
  localObservable quasiLocalObservable matrixToQuasiLocalObservable PropagatesWithin

namespace SiteDependentChain

section RegroupingIndex

open SpinSystem.PropagatesWithin

variable {d : ℤ → ℕ} [∀ y, NeZero (d y)]
  {ω : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d}

private lemma pair_eq_Ico (k : ℤ) : SpinChain.evenPair k = Finset.Ico (2 * k) (2 * k + 2) ∧
    SpinChain.leftPair k = Finset.Ico (2 * k - 1) (2 * k + 1) ∧
    SpinChain.rightPair k = Finset.Ico (2 * k + 1) (2 * k + 3) :=
  ⟨by ext y; simp [SpinChain.evenPair]; omega, by ext y; simp [SpinChain.leftPair]; omega,
   by ext y; simp [SpinChain.rightPair]; omega⟩

private lemma range_image_Ico_even (hω : PropagatesWithin ω (Finset.Icc (-1) 1))
    {k m : ℤ} (hkm : k + 1 < m) :
    ((complHom ω).comp (quasiLocalObservable d (Finset.Ico (2 * k) (2 * m)))).range =
      embeddedEvenSupportAlgebra hω k ⊔
        (quasiLocalObservable d (Finset.Ico (2 * k + 1) (2 * m - 1))).range ⊔
        embeddedOddSupportAlgebra hω (m - 1) := by
  have hr (j : ℤ) : embeddedOddSupportAlgebra hω (j - 1) ⊔ embeddedEvenSupportAlgebra hω j =
      (quasiLocalObservable d (Finset.Ico (2 * j - 1) (2 * j + 1))).range := by
    have h := hω.adjacentSupportJoin_eq_range_rightPair (j - 1)
    rwa [show j - 1 + 1 = j by ring, (pair_eq_Ico (j - 1)).2.2,
      show 2 * (j - 1) + 1 = 2 * j - 1 by ring, show 2 * (j - 1) + 3 = 2 * j + 1 by ring] at h
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - k - 2 by omega)
  obtain rfl : m = k + n + 2 := by omega
  clear hkm hn; induction n with
  | zero =>
    rw [show 2 * (k + (0 : ℕ) + 2) = 2 * k + 4 by ring,
      show 2 * k + 4 - 1 = 2 * (k + 1) + 1 by ring, show k + (0 : ℕ) + 2 - 1 = k + 1 by ring,
      starRange_comp, range_Ico_union (by omega : 2 * k ≤ 2 * k + 2) (by omega),
      StarSubalgebra.map_sup, ← starRange_comp, ← starRange_comp, ← (pair_eq_Ico k).1,
      show Finset.Ico (2 * k + 2) (2 * k + 4) = SpinChain.evenPair (k + 1) by
        rw [(pair_eq_Ico (k + 1)).1]; congr 1 <;> ring,
      complHom_eq ω, hω.range_image_evenPair_eq_adjacentSupportJoin k,
      hω.range_image_evenPair_eq_adjacentSupportJoin (k + 1), show 2 * k + 1 = 2 * (k + 1) - 1 by
        ring, ← hr (k + 1), show k + 1 - 1 = k by ring]; simp only [sup_assoc]
  | succ r ih =>
    let j := k + r + 2
    rw [show 2 * (k + (r + 1 : ℕ) + 2) = 2 * j + 2 by push_cast [j]; ring,
      show 2 * j + 2 - 1 = 2 * j + 1 by ring, show k + (r + 1 : ℕ) + 2 - 1 = j by
        push_cast [j]; ring, starRange_comp,
      range_Ico_union (by omega : 2 * k ≤ 2 * j) (by omega), StarSubalgebra.map_sup,
      ← starRange_comp, ← starRange_comp, ← (pair_eq_Ico j).1, ih, complHom_eq ω,
      hω.range_image_evenPair_eq_adjacentSupportJoin j,
      show k + (r : ℤ) + 2 - 1 = j - 1 from rfl,
      show 2 * (k + (r : ℤ) + 2) - 1 = 2 * j - 1 from rfl,
      range_Ico_union (a := 2 * k + 1) (b := 2 * j - 1) (c := 2 * j + 1) (by omega) (by omega),
      ← hr j]; simp only [sup_assoc]

private lemma commute_of_range_disjoint {S T : StarSubalgebra ℂ (QuasiLocalAlgebra d)}
    {Λ Γ : Finset ℤ} (hS : S ≤ (quasiLocalObservable d Λ).range)
    (hT : T ≤ (quasiLocalObservable d Γ).range) (hdisj : Disjoint Λ Γ) (a : S) (b : T) :
    Commute (a : QuasiLocalAlgebra d) b :=
  QuasiLocalSupportedIn.commute_of_disjoint (hS a.property) (hT b.property) hdisj

/-- One-site shift invariance of the site-dependent GNVW index
(GNVW, arXiv:0910.3675v2, Section 7.2). -/
theorem PropagatesWithin.gnvwIndex_shiftOne (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    gnvwIndex (hω.regroup strictMono_shiftOne) = gnvwIndex hω := by
  let hω1 := hω.regroup strictMono_shiftOne
  let Φ₁ := regroupQuasiLocalEquiv d strictMono_shiftOne
  let Q Λ := (quasiLocalObservable d Λ).range; let R0 := embeddedEvenSupportAlgebra hω 0
  let W Λ := ((complHom ω).comp (quasiLocalObservable d Λ)).range
  let S3 := (embeddedOddSupportAlgebra hω1 1).map (complHom Φ₁)
  let : Nontrivial (QuasiLocalAlgebra d) :=
    (quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d y)) ∅).nontrivial
  have hΦ Λ := regroupQuasiLocalEquiv_map d strictMono_shiftOne Λ
  have hShift (j : ℤ) : W (Finset.Ico (2 * j + 1) (2 * j + 3)) =
      (embeddedEvenSupportAlgebra hω1 j).map (complHom Φ₁) ⊔
        (embeddedOddSupportAlgebra hω1 j).map (complHom Φ₁) := by
    dsimp only [W]
    rw [show Finset.Ico (2 * j + 1) (2 * j + 3) = regroupExpand shiftOne (SpinChain.evenPair j) by
        rw [(pair_eq_Ico j).1, regroupExpand_Ico strictMono_shiftOne]; simp only [shiftOne]
        congr 1; ring, ← regroup_range_image strictMono_shiftOne ω,
      complHom_eq (regroupAut strictMono_shiftOne ω),
      hω1.range_image_evenPair_eq_adjacentSupportJoin j, StarSubalgebra.map_sup]
  have hsub {p q : ℤ} (h1 : 0 ≤ p) (h2 : q ≤ 5) :
      W (Finset.Ico p q) ≤ W (Finset.Ico 0 5) := by
    dsimp only [W]; rw [starRange_comp (complHom ω), starRange_comp (complHom ω)]
    exact StarSubalgebra.map_mono
      (range_quasiLocalObservable_mono _ (Finset.Ico_subset_Ico h1 h2))
  have h5 : (Q (Finset.Ico 0 5)).map (complHom ω) = R0 ⊔ Q (Finset.Ico 1 4) ⊔ S3 := by
    rw [← starRange_comp]; apply le_antisymm
    · have hmid : Q (Finset.Ico 1 4) ≤ R0 ⊔ Q (Finset.Ico 1 4) ⊔ S3 :=
        le_sup_right.trans le_sup_left
      rw [starRange_comp, range_Ico_union (by omega : (0 : ℤ) ≤ 3) (by omega),
        range_Ico_union (by omega : (0 : ℤ) ≤ 2) (by omega), StarSubalgebra.map_sup,
        StarSubalgebra.map_sup, ← starRange_comp, ← starRange_comp, ← starRange_comp]
      refine sup_le (sup_le ?_ (le_trans (fun _ hx ↦ by
        obtain ⟨A, rfl⟩ := mem_starRange_iff.mp hx
        exact range_quasiLocalObservable_mono _ (by decide) (hω _ _ ⟨A, rfl⟩)) hmid)) ?_
      · rw [show Finset.Ico (0 : ℤ) 2 = SpinChain.evenPair 0 by decide, complHom_eq ω,
          hω.range_image_evenPair_eq_adjacentSupportJoin 0]
        exact sup_le (le_sup_left.trans le_sup_left)
          ((oddSupport_le_rightPair hω 0).trans
            ((range_quasiLocalObservable_mono _ (by decide)).trans hmid))
      · rw [show Finset.Ico (3 : ℤ) 5 = Finset.Ico (2 * 1 + 1) (2 * 1 + 3) by decide]
        exact (hShift 1).trans_le <| sup_le (((StarSubalgebra.map_mono (evenSupport_le_leftPair
          hω1 1)).trans_eq (hΦ _)).trans
            ((range_quasiLocalObservable_mono _ (by decide)).trans hmid)) le_sup_right
    · have hE := (range_image_Ico_even hω (k := 0) (m := 2) (by omega)).symm.trans_le
        (hsub le_rfl (by omega))
      have hS2 : Q (Finset.Ico 2 4) ≤ W (Finset.Ico 0 5) := by
        rw [congrArg Q (by decide : Finset.Ico (2 : ℤ) 4 =
            regroupExpand shiftOne (SpinChain.rightPair 0))]
        dsimp only [Q]
        rw [← hΦ, ← hω1.adjacentSupportJoin_eq_range_rightPair 0, StarSubalgebra.map_sup]
        exact sup_le ((le_sup_right.trans_eq (hShift 0).symm).trans (hsub (by decide) (by decide)))
          ((le_sup_left.trans_eq (hShift 1).symm).trans (hsub (by decide) (by decide)))
      refine sup_le (sup_le ((le_sup_left.trans le_sup_left).trans hE) ?_)
        ((le_sup_right.trans_eq (hShift 1).symm).trans (hsub (by decide) (by decide)))
      rw [show Q (Finset.Ico 1 4) = Q (Finset.Ico 1 3) ⊔ Q (Finset.Ico 3 4) from
        range_Ico_union (by omega) (by omega)]
      exact sup_le ((le_sup_right.trans le_sup_left).trans hE)
        ((range_quasiLocalObservable_mono _ (by decide)).trans hS2)
  let r0 := supportAlgebraMatrixSize hω 0; let s3 := supportAlgebraMatrixSize hω1 3
  let M := ∏ y ∈ Finset.Ico (1 : ℤ) 4, d y
  have : NeZero M := ⟨Finset.prod_ne_zero_iff.mpr fun y _ ↦ NeZero.ne (d y)⟩
  obtain ⟨eR0⟩ := (supportAlgebraMatrixSize_spec hω).2.1 0
  obtain ⟨eS3⟩ := (supportAlgebraMatrixSize_spec hω1).2.2.1 1
  have hLsup : R0 ≤ Q (Finset.Ico (-1) 1) :=
    (evenSupport_le_leftPair hω 0).trans_eq (congrArg Q (by decide))
  have hUsup : S3 ≤ Q (Finset.Ico 4 6) := (StarSubalgebra.map_mono
    (oddSupport_le_rightPair hω1 1)).trans_eq <| (hΦ _).trans (congrArg Q (by decide))
  have hTotal := StarSubalgebra.commutingSupEquivMatrix _ _
    (commute_of_range_disjoint (sup_le (hLsup.trans (range_quasiLocalObservable_mono _ (by decide)))
      (range_quasiLocalObservable_mono _ (by decide)) : _ ≤ Q (Finset.Ico (-1) 4))
      hUsup (by decide))
    (StarSubalgebra.commutingSupEquivMatrix _ _ (commute_of_range_disjoint hLsup le_rfl (by decide))
      ((supportEmbeddingEquiv (SpinChain.leftPair 0) (evenSupportAlgebra hω 0)).symm.trans eR0)
      (rangeLocalMatrixEquiv d (Finset.Ico 1 4)))
    ((complEquivMap Φ₁ (embeddedOddSupportAlgebra hω1 1)).symm.trans
      ((supportEmbeddingEquiv (SpinChain.rightPair 1) (oddSupportAlgebra hω1 1)).symm.trans eS3))
  let e5 : ↥(R0 ⊔ Q (Finset.Ico 1 4) ⊔ S3) ≃⋆ₐ[ℂ]
      Matrix (Fin (∏ y ∈ Finset.Ico (0 : ℤ) 5, d y)) _ ℂ := by
    rw [← h5]; exact (complEquivMap ω (Q (Finset.Ico 0 5))).symm.trans
      (rangeLocalMatrixEquiv d (Finset.Ico 0 5))
  have hcancel : r0 * s3 = d 0 * d 4 := Nat.eq_of_mul_eq_mul_right (NeZero.pos M) <| by
    have h : r0 * M * s3 = ∏ y ∈ Finset.Ico (0 : ℤ) 5, d y :=
      Matrix.matrixAlgEquiv_fin_eq (hTotal.symm.trans e5).toAlgEquiv
    rw [show ∏ y ∈ Finset.Ico (0 : ℤ) 5, d y = d 0 * M * d 4 by
        rw [show Finset.Ico (0 : ℤ) 5 = insert 0 (insert 4 (Finset.Ico 1 4)) by decide,
          Finset.prod_insert (by decide), Finset.prod_insert (by decide)]; ring,
      mul_right_comm r0 M s3, mul_right_comm (d 0) M (d 4)] at h; exact h
  apply Subtype.ext
  rw [coe_gnvwIndex_eq_odd hω1 1, coe_gnvwIndex_eq_even hω 0, mul_zero,
    show 2 * (1 : ℤ) + 1 = 3 by norm_num, Fintype.card_fin, Fintype.card_fin,
    show regroupDim d shiftOne 3 = d 4 by
      rw [regroupDim, show regroupCell shiftOne 3 = {4} by decide, Finset.prod_singleton],
    div_eq_div_iff (by exact_mod_cast NeZero.ne s3) (by exact_mod_cast NeZero.ne (d 0))]
  exact_mod_cast (show d 4 * d 0 = r0 * s3 by rw [Nat.mul_comm, hcancel])

/-- Wide-cell regrouping invariance with even outer boundary sites: if every cell
\([g(n), g(n+1))\) has length at least \(4\) and \(g(0), g(2)\) are even, then regrouping
along \(g\) preserves the site-dependent GNVW index (GNVW, arXiv:0910.3675v2, Section 7.2). -/
theorem PropagatesWithin.gnvwIndex_regroup_of_gap_four_even_ends
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) {g : ℤ → ℤ}
    (hg4 : ∀ n : ℤ, g n + 4 ≤ g (n + 1)) (hg : StrictMono g)
    (hg0 : g 0 % 2 = 0) (hg2 : g 2 % 2 = 0) :
    gnvwIndex (hω.regroup hg) = gnvwIndex hω := by
  let : Nontrivial (QuasiLocalAlgebra d) :=
    (quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d y)) ∅).nontrivial
  let k := g 0 / 2; let b := g 1; let m := g 2 / 2; let Φ := regroupQuasiLocalEquiv d hg
  let Q Λ := (quasiLocalObservable d Λ).range
  have ha : g 0 = 2 * k := by omega
  have hc : g 2 = 2 * m := by omega
  have hbd : 2 * k + 4 ≤ b ∧ b + 4 ≤ 2 * m ∧ g (-1) + 4 ≤ 2 * k ∧ 2 * m + 4 ≤ g 3 :=
    ⟨ha ▸ hg4 0, hc ▸ hg4 1, by simpa [ha] using hg4 (-1), hc ▸ hg4 2⟩
  let FL := embeddedEvenSupportAlgebra hω k ⊔ Q (Finset.Ico (2 * k + 1) b)
  let FR := Q (Finset.Ico b (2 * m - 1)) ⊔ embeddedOddSupportAlgebra hω (m - 1)
  have hmapSymm Λ : (Q (regroupExpand g Λ)).map (complHom Φ.symm) =
      (quasiLocalObservable (regroupDim d g) Λ).range := by
    dsimp only [Q]; rw [← regroupQuasiLocalEquiv_map d hg Λ, map_complHom_symm_map Φ]
  have hEvenG := embeddedEvenSupportAlgebra_eq_of_split (hω.regroup hg) 0
    (FL := FL.map (complHom Φ.symm)) (FR := FR.map (complHom Φ.symm))
    ((StarSubalgebra.map_mono <| by
      rw [show SpinChain.leftPair 0 = Finset.Ico (-1) 1 by decide, regroupExpand_Ico hg]
      exact sup_le ((evenSupport_le_leftPair hω k).trans (range_quasiLocalObservable_mono _ <| by
        rw [(pair_eq_Ico k).2.1]; exact Finset.Ico_subset_Ico (by omega) (by omega)))
        (range_quasiLocalObservable_mono _
          (Finset.Ico_subset_Ico (by omega) le_rfl))).trans_eq (hmapSymm _))
    ((StarSubalgebra.map_mono <| by
      rw [show SpinChain.rightPair 0 = Finset.Ico 1 3 by decide, regroupExpand_Ico hg]
      exact sup_le (range_quasiLocalObservable_mono _ (Finset.Ico_subset_Ico le_rfl (by omega)))
        ((oddSupport_le_rightPair hω _).trans (range_quasiLocalObservable_mono _ <| by
          rw [(pair_eq_Ico _).2.2]; exact Finset.Ico_subset_Ico (by omega) (by omega)))).trans_eq
      (hmapSymm _)) (by
      rw [← StarSubalgebra.map_sup, ← show ((complHom ω).comp
          (quasiLocalObservable d (Finset.Ico (2 * k) (2 * m)))).range = FL ⊔ FR by
            rw [range_image_Ico_even hω (by omega),
              range_Ico_union (by omega : 2 * k + 1 ≤ b) (by omega)]
            simp only [FL, FR, Q, sup_assoc],
        ← show regroupExpand g (SpinChain.evenPair 0) = Finset.Ico (2 * k) (2 * m) by
            rw [show SpinChain.evenPair 0 = Finset.Ico 0 2 by decide, regroupExpand_Ico hg, ha, hc],
        ← regroup_range_image hg ω (SpinChain.evenPair 0), map_complHom_symm_map Φ])
  obtain ⟨eLk⟩ := (supportAlgebraMatrixSize_spec hω).2.1 k
  let M0 := ∏ y ∈ Finset.Ico (2 * k + 1) b, d y
  have : NeZero M0 := ⟨Finset.prod_ne_zero_iff.mpr fun y _ ↦ NeZero.ne (d y)⟩
  let eFL := StarSubalgebra.commutingSupEquivMatrix _ _
    (commute_of_range_disjoint (evenSupport_le_leftPair hω k) le_rfl
      (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [(pair_eq_Ico k).2.1] at h1; simp only [Finset.mem_Ico] at h1 h2; omega))
    ((supportEmbeddingEquiv _ _).symm.trans eLk)
      (rangeLocalMatrixEquiv d (Finset.Ico (2 * k + 1) b))
  let eSwap : ↥(embeddedEvenSupportAlgebra (hω.regroup hg) 0) ≃⋆ₐ[ℂ] ↥FL := by
    rw [hEvenG]; exact (complEquivMap Φ.symm FL).symm
  have hDg0 : regroupDim d g 0 = d (2 * k) * M0 := by
    rw [regroupDim, regroupCell, zero_add, ha, show Finset.Ico (2 * k) (g 1) = insert (2 * k)
      (Finset.Ico (2 * k + 1) b) by ext y; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp)]
  apply Subtype.ext
  rw [coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv (hω.regroup hg) 0
      ((supportEmbeddingEquiv _ _).trans (eSwap.trans eFL)),
    mul_zero, Fintype.card_fin, hDg0, coe_gnvwIndex_eq_even hω k, Fintype.card_fin]
  change ((supportAlgebraMatrixSize hω (2 * k) * M0 : ℕ) : ℚ) /
      ((d (2 * k) * M0 : ℕ) : ℚ) = _
  push_cast; exact mul_div_mul_right _ _ (by exact_mod_cast NeZero.ne M0)

/-- Arbitrary strictly increasing regrouping invariance of the site-dependent GNVW index
(GNVW, arXiv:0910.3675v2, Section 7.2). -/
theorem PropagatesWithin.gnvwIndex_regroup (hω : PropagatesWithin ω (Finset.Icc (-1) 1))
    {f : ℤ → ℤ} (hf : StrictMono f) : gnvwIndex (hω.regroup hf) = gnvwIndex hω := by
  have hsame {h : ℤ → ℤ} (hh4 : ∀ n : ℤ, h n + 4 ≤ h (n + 1)) (hh : StrictMono h)
      (hpar : h 0 % 2 = h 2 % 2) : gnvwIndex (hω.regroup hh) = gnvwIndex hω := by
    by_cases h0 : h 0 % 2 = 0
    · exact gnvwIndex_regroup_of_gap_four_even_ends hω hh4 hh h0 (hpar ▸ h0)
    · let h' n := h n - 1
      have hh' : StrictMono h' := fun _ _ hlt ↦ sub_lt_sub_right (hh hlt) 1
      obtain ⟨_, hcomp⟩ := gnvwIndex_regroup_comp strictMono_shiftOne hh' hh
        (fun n ↦ by simp [shiftOne, h']) ((hω.regroup strictMono_shiftOne).regroup hh')
      exact hcomp.symm.trans <| (gnvwIndex_regroup_of_gap_four_even_ends
        (hω.regroup strictMono_shiftOne) (fun n ↦ by dsimp only [h']; have := hh4 n; omega) hh'
        (by dsimp only [h']; omega) (by dsimp only [h']; omega)).trans (gnvwIndex_shiftOne hω)
  have hlin (s t : ℤ) (hs : 1 ≤ s) (hpar : f (4 * t) % 2 = f (4 * (s * 2 + t)) % 2) :
      gnvwIndex (hω.regroup hf) = gnvwIndex hω := by
    let p n := 4 * (s * n + t)
    have hp4 : ∀ n : ℤ, p n + 4 ≤ p (n + 1) := fun n ↦ by dsimp only [p]; linarith
    have hp : StrictMono p := fun _ _ hlt ↦ by dsimp only [p]; nlinarith
    have hfp4 : ∀ n : ℤ, (f ∘ p) n + 4 ≤ (f ∘ p) (n + 1) := fun n ↦ by
      have h1 := strictMono_int_add_le hf (p n) 4; push_cast at h1
      exact h1.trans (hf.monotone (hp4 n))
    obtain ⟨_, hcomp⟩ := gnvwIndex_regroup_comp hf hp (hf.comp hp) (fun _ ↦ rfl)
      ((hω.regroup hf).regroup hp)
    exact (gnvwIndex_regroup_of_gap_four_even_ends (hω.regroup hf) hp4 hp
      (by dsimp only [p]; omega) (by dsimp only [p]; omega)).symm.trans <|
      hcomp.trans (hsame hfp4 (hf.comp hp) (by simpa [p] using hpar))
  exact if h08 : f 0 % 2 = f 8 % 2 then hlin 1 0 le_rfl (by simpa using h08)
    else if h816 : f 8 % 2 = f 16 % 2 then hlin 1 2 le_rfl (by simpa using h816)
    else hlin 2 0 (by omega) (by norm_num; omega)

end RegroupingIndex

private lemma strictMono_mul_nat (L : ℕ) [NeZero L] :
    StrictMono (fun n : ℤ ↦ (L : ℤ) * n) :=
  fun _ _ h ↦ mul_lt_mul_of_pos_left h (by exact_mod_cast NeZero.pos L)

private lemma expandedRegion_eq_regroupExpand (L : ℕ) [NeZero L] (Λ : Finset ℤ) :
    SpinChain.expandedRegion L Λ = regroupExpand (fun n ↦ (L : ℤ) * n) Λ := by
  have hL : 0 < (L : ℤ) := by exact_mod_cast NeZero.pos L
  ext z; rw [SpinChain.mem_expandedRegion, Int.divModEquiv_apply,
    mem_regroupExpand_iff (strictMono_mul_nat L), show regroupCellOf (strictMono_mul_nat L) z =
      z / (L : ℤ) by rw [regroupCellOf_eq_iff (strictMono_mul_nat L), regroupCell, Finset.mem_Ico]
                     have := Int.emod_add_mul_ediv z (L : ℤ); have := Int.emod_nonneg z hL.ne'
                     have := Int.emod_lt_of_pos z hL; constructor <;> linarith]

end SiteDependentChain

/-! ### Homogeneous uniform blocking invariance and multi-blocking uniqueness -/

namespace SpinChain

open SiteDependentChain (complHom complHom_eq starRange_comp starRange_trans map_complHom_symm_map
  mem_starRange_iff homogQuasiLocalEquiv homogQuasiLocalEquiv_range strictMono_mul_nat
  expandedRegion_eq_regroupExpand regroupQuasiLocalEquiv regroupQuasiLocalEquiv_map regroupAut
  propagatesWithin_homogConjugate gnvwIndex_homogConjugate_eq
  propagatesWithin_and_gnvwIndex_of_regionPreservingEquiv gnvwIndex_regroup_comp)

/-- Blocking a symmetric radius-\(R\) propagation interval by \(L \ge \max(R, 1)\) produces
nearest-neighbour propagation. -/
theorem blockedNeighborhood_symmetric_Icc_subset {R L : ℕ} [NeZero L] (hRL : R ≤ L) :
    blockedNeighborhood L (Finset.Icc (-(R : ℤ)) (R : ℤ)) ⊆ Finset.Icc (-1) 1 := by
  intro b hb; obtain ⟨r, s, n, hn, hrs⟩ := (mem_blockedNeighborhood_iff_exists_eq L _ b).mp hb
  rw [Finset.mem_Icc] at hn ⊢
  have : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  have : (R : ℤ) ≤ L := by exact_mod_cast hRL
  have : (0 : ℤ) ≤ r ∧ (r : ℤ) < L ∧ (0 : ℤ) ≤ s ∧ (s : ℤ) < L :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast r.isLt, Nat.cast_nonneg _, by exact_mod_cast s.isLt⟩
  constructor <;> nlinarith only [hRL, hn, hrs, this]

section HomogeneousBlocking

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  {ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}

private lemma map_symm_map {A B : Type*} [Semiring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [Semiring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B] (e : A ≃⋆ₐ[ℂ] B)
    (S : StarSubalgebra ℂ A) : (S.map e.toStarAlgHom).map e.symm.toStarAlgHom = S := by
  rw [StarSubalgebra.map_map, show e.symm.toStarAlgHom.comp e.toStarAlgHom = StarAlgHom.id ℂ A
    from StarAlgHom.ext e.symm_apply_apply, StarSubalgebra.map_id]

/-- The image of a star-subalgebra along a zigzag of four isomorphisms. -/
private lemma range_comp_zigzag {R A B C D E : Type*} [Semiring R] [Algebra ℂ R] [StarRing R]
    [StarModule ℂ R] [Semiring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [Semiring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    [Semiring C] [Algebra ℂ C] [StarRing C] [StarModule ℂ C]
    [Semiring D] [Algebra ℂ D] [StarRing D] [StarModule ℂ D]
    [Semiring E] [Algebra ℂ E] [StarRing E] [StarModule ℂ E]
    (f : R →⋆ₐ[ℂ] A) (e₁ : B ≃⋆ₐ[ℂ] A) (e₂ : B ≃⋆ₐ[ℂ] C) (e₃ : C ≃⋆ₐ[ℂ] D) (e₄ : E ≃⋆ₐ[ℂ] D)
    {SB : StarSubalgebra ℂ B} {SC : StarSubalgebra ℂ C} {SD : StarSubalgebra ℂ D}
    {SE : StarSubalgebra ℂ E} (h₁ : SB.map e₁.toStarAlgHom = f.range)
    (h₂ : SB.map e₂.toStarAlgHom = SC) (h₃ : SC.map e₃.toStarAlgHom = SD)
    (h₄ : SE.map e₄.toStarAlgHom = SD) :
    ((((e₁.symm.trans e₂).trans e₃).trans e₄.symm).toStarAlgHom.comp f).range = SE := by
  have hchain : (((f.range.map e₁.symm.toStarAlgHom).map e₂.toStarAlgHom).map
      e₃.toStarAlgHom).map e₄.symm.toStarAlgHom = SE := by
    rw [← h₁, map_symm_map, h₂, h₃, ← h₄, map_symm_map]
  rw [← hchain, StarSubalgebra.map_map, StarSubalgebra.map_map, StarSubalgebra.map_map,
    starRange_comp]
  rfl

private lemma gnvwIndex_blocked_eq_regroup {L : ℕ} [NeZero L]
    (hL : PropagatesWithin (blockedAutomorphism α L ω) (Finset.Icc (-1) 1)) :
    ∃ hR : SiteDependentChain.PropagatesWithin (regroupAut (strictMono_mul_nat L)
          ((homogQuasiLocalEquiv α).symm.trans (ω.trans (homogQuasiLocalEquiv α))))
        (Finset.Icc (-1) 1),
      SpinSystem.PropagatesWithin.gnvwIndex hL = SpinSystem.PropagatesWithin.gnvwIndex hR := by
  let Hα := homogQuasiLocalEquiv α; let Hβ := homogQuasiLocalEquiv (Fin L → α)
  let Φ := regroupQuasiLocalEquiv (fun _ ↦ Fintype.card α) (strictMono_mul_nat L)
  let Ψ := ((Hβ.symm.trans (quasiLocalBlocking α L)).trans Hα).trans Φ.symm
  obtain ⟨hR, hEq⟩ := propagatesWithin_and_gnvwIndex_of_regionPreservingEquiv
    (regroupAut (strictMono_mul_nat L) (Hα.symm.trans (ω.trans Hα)))
    (propagatesWithin_homogConjugate hL) Ψ (fun Λ ↦
      range_comp_zigzag _ Hβ (quasiLocalBlocking α L) Hα Φ
        (homogQuasiLocalEquiv_range (Fin L → α) Λ) (quasiLocalBlocking_range α L Λ)
        (homogQuasiLocalEquiv_range α _) ((regroupQuasiLocalEquiv_map _ (strictMono_mul_nat L)
          Λ).trans (by rw [expandedRegion_eq_regroupExpand L Λ])))
    fun x ↦ by
      simp only [Ψ, Hα, Hβ, Φ, regroupAut, blockedAutomorphism, StarAlgEquiv.trans_apply,
        StarAlgEquiv.apply_symm_apply, StarAlgEquiv.symm_apply_apply]
  exact ⟨hR, (gnvwIndex_homogConjugate_eq hL).symm.trans hEq⟩

/-- Uniform \(L\)-blocking of a nearest-neighbour homogeneous QCA still propagates within
\(\{-1, 0, 1\}\). -/
theorem PropagatesWithin.blockedNearestNeighbor (hω : PropagatesWithin ω (Finset.Icc (-1) 1))
    (L : ℕ) [NeZero L] : PropagatesWithin (blockedAutomorphism α L ω) (Finset.Icc (-1) 1) :=
  (PropagatesWithin.blocked hω).mono <| by simpa only [Nat.cast_one] using
    blockedNeighborhood_symmetric_Icc_subset (R := 1) (L := L) (Nat.pos_of_ne_zero (NeZero.ne L))

/-- Uniform \(L\)-blocking invariance of the homogeneous GNVW index
(GNVW, arXiv:0910.3675v2, Section 7.2; CPSV17, arXiv:1703.09188, Appendix). -/
theorem PropagatesWithin.gnvwIndex_blocked (hω : PropagatesWithin ω (Finset.Icc (-1) 1))
    (L : ℕ) [NeZero L] :
    SpinSystem.PropagatesWithin.gnvwIndex (PropagatesWithin.blockedNearestNeighbor hω L) =
      SpinSystem.PropagatesWithin.gnvwIndex hω := by
  obtain ⟨_, hEq⟩ := gnvwIndex_blocked_eq_regroup (PropagatesWithin.blockedNearestNeighbor hω L)
  exact hEq.trans <| (SiteDependentChain.PropagatesWithin.gnvwIndex_regroup
    (propagatesWithin_homogConjugate hω) (strictMono_mul_nat L)).trans
    (gnvwIndex_homogConjugate_eq hω)

/-- Multi-blocking uniqueness: any two positive block lengths \(k_1, k_2 \ge 1\) under which
\(\omega\) becomes nearest-neighbour yield the same GNVW index
(GNVW, arXiv:0910.3675v2, Section 7.2; CPSV17, arXiv:1703.09188, Appendix). -/
theorem gnvwIndex_blocked_eq_of_propagatesWithin {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (h₁ : PropagatesWithin (blockedAutomorphism α k₁ ω) (Finset.Icc (-1) 1))
    (h₂ : PropagatesWithin (blockedAutomorphism α k₂ ω) (Finset.Icc (-1) 1)) :
    SpinSystem.PropagatesWithin.gnvwIndex h₁ = SpinSystem.PropagatesWithin.gnvwIndex h₂ := by
  obtain ⟨hR₁, heq₁⟩ := gnvwIndex_blocked_eq_regroup h₁
  obtain ⟨hR₂, heq₂⟩ := gnvwIndex_blocked_eq_regroup h₂
  have : NeZero (k₁ * k₂) := ⟨mul_ne_zero (NeZero.ne k₁) (NeZero.ne k₂)⟩
  obtain ⟨_, h12⟩ := gnvwIndex_regroup_comp (strictMono_mul_nat k₁) (strictMono_mul_nat k₂)
    (strictMono_mul_nat (k₁ * k₂)) (fun _ ↦ by push_cast; ring) (hR₁.regroup _)
  obtain ⟨_, h21⟩ := gnvwIndex_regroup_comp (strictMono_mul_nat k₂) (strictMono_mul_nat k₁)
    (strictMono_mul_nat (k₁ * k₂)) (fun _ ↦ by push_cast; ring) (hR₂.regroup _)
  exact heq₁.trans <| (hR₁.gnvwIndex_regroup _).symm.trans <|
    h12.trans <| h21.symm.trans <| (hR₂.gnvwIndex_regroup _).trans heq₂.symm

/-- Well-definedness of the GNVW index for any finite-propagation QCA: there is a unique positive
rational agreed upon by every nearest-neighbour blocking length
(GNVW, arXiv:0910.3675v2, Section 7.2; CPSV17, arXiv:1703.09188, Appendix). -/
theorem HasFinitePropagation.existsUnique_blocked_gnvwIndex (hω : HasFinitePropagation ω) :
    ∃! q : {q : ℚ // 0 < q}, ∀ (k : ℕ) [NeZero k]
      (hk : PropagatesWithin (blockedAutomorphism α k ω) (Finset.Icc (-1) 1)),
      SpinSystem.PropagatesWithin.gnvwIndex hk = q := by
  obtain ⟨k₀, _, hprop₀⟩ := HasFinitePropagation.exists_blocked_nearest_neighbor hω
  refine ⟨SpinSystem.PropagatesWithin.gnvwIndex hprop₀, fun k _ hk ↦
    gnvwIndex_blocked_eq_of_propagatesWithin hk hprop₀, fun q hq ↦ (hq k₀ hprop₀).symm⟩

end HomogeneousBlocking

end SpinChain
