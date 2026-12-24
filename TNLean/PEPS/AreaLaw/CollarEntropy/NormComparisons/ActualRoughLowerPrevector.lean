/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Representation.Bell.LabelDimensionRemainder
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.AugmentedReplicaPrevectorProperties
public import TNLean.PEPS.AreaLaw.Collar.Scales.Exponents
public import QICLean.ManyBody.Entropy.Template.TwoFamilies
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualTerminalPartitions
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualScanMeasures
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.AugmentedRootCompression
public import QICLean.Algebra.Hermitian.OrthogonalProjection
public import QICLean.ManyBody.Replica.LowDefect.RegionalRoughLowerNorm
public import QICLean.Analysis.Parameter.RoughLowerCoefficient

/-!
# The same supplied physical sequence in the actual rough lower estimate

The supplied physical prevector and its supplied auxiliary labels are retained.
The comparison holds at every positive band weight at most one half; the
weight-four theorem is a specialization of this comparison.
Its nonzero/norm and little-o label conclusions are used directly; symmetry and
both auxiliary-label equations are derived for the literal augmented prevector.
The resulting root, normalized filtered vector and mean energy are the actual
fill or charge objects. No marginal-moment or small-energy hypothesis occurs.

Source: OpenAI area-law manuscript, `07-comparators.tex`, lines 130--169,
255--281 and 585--651; `08-scanner.tex`, lines 400--474 and 755--769,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

It also contains the following results.

* `TNLean.PEPS.AreaLaw.Scan.CollarScan.terminalPartition_geometry`,
  `TNLean.PEPS.AreaLaw.Scan.CollarScan.augmentedReplicaPrevector_comp_equiv`,
  `TNLean.PEPS.AreaLaw.Scan.CollarScan.suppliedPrevector_augmented_properties`,
  `TNLean.PEPS.AreaLaw.Scan.CollarScan.augmented_prevector_pullback`,
  `TNLean.PEPS.AreaLaw.Scan.CollarScan.actualScan_root_compressed_bandProduct`: shared
  terminal-partition geometry, augmented-coordinate prevector properties, and
  compressed-to-actual root-transport engine.
* `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_actualScan_rough_lower_norm_of_weight`,
  `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_actualScan_rough_lower_norm`: the actual rough lower
  comparison at an arbitrary fixed band weight.
-/

@[expose] public section

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology

open ManyBody (AdmissibleSupport PlaneInteraction)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open ActualTerminals

local instance actualLowerOriginalConfigDecidableEq
    {V : Type} [Fintype V] [DecidableEq V] (q d k : ℕ) :
    DecidableEq (Config k
      (addedSiteSpace (addedSiteSpace (fun _ : V => Fin q) (Fin d)) (Fin d))) :=
  Fintype.decidablePiFintype

open Classical in
/-- The actual terminal family supplies disjoint near and middle regions,
ordered nesting across bands, and the exact far complement.
Source: OpenAI area-law manuscript, `08-scanner.tex`, lines 83--154 and
416--451, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem terminalPartition_geometry
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
    (S : CollarScan V I) (Horizon : ℕ) :
    let σ := terminalPartition S Horizon
    let Q := fun j g => receiving (σ j g) false
    let Y := fun j g => middle (σ j g)
    (∀ j g, Disjoint (Q j g) (Y j g)) ∧
      (∀ j j' g g', g < g' → Q j g ∪ Y j g ⊆ Q j' g') ∧
      (∀ j g, receiving (σ j g) true = (Q j g ∪ Y j g)ᶜ) := by
  classical
  intro σ Q Y
  refine ⟨fun j g => ?_, ?_, fun j g => ?_⟩
  · simp only [Q, Y, receiving, middle]
    exact Finset.disjoint_filter.mpr fun _ _ hx hy => by
      have hfalse : (some false : Option Bool) = none := hx.symm.trans hy
      cases hfalse
  · exact fun
      | Sum.inl ⟨_, hist⟩, Sum.inl ⟨_, hist'⟩, g, g', hgg' =>
        S.state_near_middle_subset_later_near hist hist' g g' hgg'
      | Sum.inl ⟨_, hist⟩, Sum.inr ⟨_, hist'⟩, g, g', hgg' =>
        S.state_near_middle_subset_later_old_near hist hist' g g' hgg'
      | Sum.inr ⟨_, hist⟩, Sum.inl ⟨_, hist'⟩, g, g', hgg' =>
        S.old_near_middle_subset_later_state_near hist hist' g g' hgg'
      | Sum.inr ⟨_, hist⟩, Sum.inr ⟨_, hist'⟩, g, g', hgg' =>
        S.oldChargeState_near_middle_subset_later_near hist hist' g g' hgg'
  · ext x
    cases hx : σ j g x with
    | none => simp [Q, Y, receiving, middle, hx]
    | some side => cases side <;> simp [Q, Y, receiving, middle, hx]

/-- Pulling the literal augmented replica prevector back along the augmented
replica configuration equivalence recovers the global-copy prevector.
Source: OpenAI area-law manuscript, `07-comparators.tex`, lines 130--153,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem augmentedReplicaPrevector_comp_equiv
    {V : Type} [Fintype V] [DecidableEq V] (q d k : ℕ)
    (Ω : (V → Fin q) → ℂ) (ell : IrrepLabel (Equiv.Perm (Fin k))) :
    (replicaPrevector Ω d k ell ∘ augmentedSumReplicaCopiesEquiv q d k) ∘
        augmentedReplicaConfigurationEquiv (V := V) q d k =
      replicaPrevector Ω d k ell ∘
        globalReplicaCopiesEquiv (fun _ : V => Fin q) (Fin d) (Fin d) k := by
  simp only [augmentedSumReplicaCopiesEquiv, Equiv.coe_trans,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

open Classical in
/-- A supplied nonzero, sub-unit global replica prevector keeps its
nonvanishing, Euclidean norm bound, copy symmetry, and both original
auxiliary-label equations in augmented scanner coordinates.
Source: OpenAI area-law manuscript, `07-comparators.tex`, lines 130--153,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem suppliedPrevector_augmented_properties
    {Λ : Finset (ℤ × ℤ)} (q d k : ℕ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q))
    (ell : IrrepLabel (Equiv.Perm (Fin k)))
    (hpre :
      let β := fun _ : ↥Λ => Fin q
      let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k ell ∘
        globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
      ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) :
    let β := fun _ : ↥Λ => Fin q
    let n := augmentedDimensions (V := ↥Λ) q (fun _ => d)
    let pre : Config k (fun v => Fin (n v)) → ℂ :=
      replicaPrevector Ωt d k ell ∘ augmentedSumReplicaCopiesEquiv q d k
    let e := augmentedReplicaConfigurationEquiv (V := ↥Λ) q d k
    let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
    pre ≠ 0 ∧ ‖WithLp.toLp 2 pre‖ ≤ 1 ∧
      symProj (copyPerm ((v : ↥Λ ⊕ Bool) → Fin (n v)) k) *ᵥ pre = pre ∧
      labelProj (subsystemPerm k ι₀ {some none}) ell *ᵥ (pre ∘ e) = pre ∘ e ∧
      labelProj (subsystemPerm k ι₀ {none}) ell *ᵥ (pre ∘ e) = pre ∘ e := by
  classical
  intro β n pre e ι₀
  have hpreEq : pre ∘ e = replicaPrevector Ωt d k ell ∘
      globalReplicaCopiesEquiv β (Fin d) (Fin d) k :=
    augmentedReplicaPrevector_comp_equiv (V := ↥Λ) q d k Ωt ell
  have haux := labelProj_globalReplicaCopiesEquiv_auxiliary β (Fin d) (Fin d) k ell ell
  have hfixed := replicaPrevector_auxiliary_label_fixed Ωt d k ell
  refine ⟨(augmentedReplicaPrevector_ne_zero_iff_global q d k Ωt ell).mpr hpre.left,
    (norm_augmentedReplicaPrevector_eq_global q d k Ωt ell).trans_le hpre.right,
    symProj_mulVec_augmentedReplicaPrevector q d k Ωt ell, ?_, ?_⟩
  · rw [hpreEq, ← haux.left]
    simpa only [Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id] using
      congrArg (fun v => v ∘ globalReplicaCopiesEquiv β (Fin d) (Fin d) k) hfixed.left
  · rw [hpreEq, ← haux.right]
    simpa only [Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id] using
      congrArg (fun v => v ∘ globalReplicaCopiesEquiv β (Fin d) (Fin d) k) hfixed.right

open Classical in
/-- Pulling a nonzero, sub-unit, copy-symmetric vector back along the augmented
replica coordinate equivalence preserves nonvanishing, norm bound, and copy
symmetry in the original site coordinates.
Source: OpenAI area-law manuscript, `07-comparators.tex`, lines 80--153,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem augmented_prevector_pullback
    {V : Type} [Fintype V] [DecidableEq V] (q d k : ℕ)
    (pre : Config k (fun v => Fin (augmentedDimensions (V := V) q (fun _ => d) v)) → ℂ)
    (hpre : pre ≠ 0) (hprenorm : ‖WithLp.toLp 2 pre‖ ≤ 1)
    (hsym : symProj (copyPerm ((v : V ⊕ Bool) →
      Fin (augmentedDimensions (V := V) q (fun _ => d) v)) k) *ᵥ pre = pre)
    (hSymm :
      symProj (copyPerm ((o : Option (Option V)) →
        addedSiteSpace (addedSiteSpace (fun _ : V => Fin q) (Fin d)) (Fin d) o) k) =
      (symProj (copyPerm ((v : V ⊕ Bool) →
        Fin (augmentedDimensions (V := V) q (fun _ => d) v)) k)).submatrix
        (augmentedReplicaConfigurationEquiv (V := V) q d k)
        (augmentedReplicaConfigurationEquiv (V := V) q d k)) :
    let β := fun _ : V => Fin q
    let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
    let e := augmentedReplicaConfigurationEquiv (V := V) q d k
    let ξ : EuclideanSpace ℂ (Config k ι₀) := WithLp.toLp 2 (pre ∘ e)
    ξ ≠ 0 ∧ ‖ξ‖ ≤ 1 ∧ symProj (copyPerm ((o : Option (Option V)) → ι₀ o) k) *ᵥ ξ = ξ := by
  classical
  intro β ι₀ e ξ
  refine ⟨?_, ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).norm_map
      (WithLp.toLp 2 pre)).trans_le hprenorm, ?_⟩
  · intro hzero
    apply hpre
    funext x
    change pre x = 0
    have hx : pre (e (e.symm x)) = 0 :=
      congrArg (fun v : EuclideanSpace ℂ (Config k ι₀) => v (e.symm x)) hzero
    simpa only [Equiv.apply_symm_apply] using hx
  · change symProj (copyPerm ((o : Option (Option V)) → ι₀ o) k) *ᵥ (pre ∘ e) = pre ∘ e
    rw [show symProj (copyPerm ((o : Option (Option V)) → ι₀ o) k) =
      (symProj (copyPerm ((v : V ⊕ Bool) →
        Fin (augmentedDimensions (V := V) q (fun _ => d) v)) k)).submatrix e e from hSymm]
    simpa only [Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id] using
      congrArg (fun v : Config k (fun x =>
        Fin (augmentedDimensions (V := V) q (fun _ => d) x)) → ℂ => v ∘ e) hsym

open Classical in
/-- Compress the literal actual fill and charge roots at a fixed replica count
onto a single symmetric-subspace range isometry in the original site
coordinates, for any region presentation `(QP, QF, QY)` of the terminal
partitions.
Source: OpenAI area-law manuscript, `06-transport.tex`, lines 251--286 and
388--392; `07-comparators.tex`, lines 80--110 and 332--651; `08-scanner.tex`,
lines 349--474, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem actualScan_root_compressed_bandProduct
    {I : Type} [Fintype I] [LinearOrder I]
    {Λ : Finset (ℤ × ℤ)} {q d : ℕ} [NeZero q] [NeZero d]
    (S : CollarScan ↥Λ I) (hm : 0 < S.m) (hM : 0 < S.M) (Horizon : ℕ)
    (a : ℝ) (ha : 0 < a) (k : ℕ)
    (pre : Config k (fun v => Fin (augmentedDimensions (V := ↥Λ) q (fun _ => d) v)) → ℂ)
    (hsym : symProj (copyPerm ((v : ↥Λ ⊕ Bool) →
      Fin (augmentedDimensions (V := ↥Λ) q (fun _ => d) v)) k) *ᵥ pre = pre)
    (QP QF QY : terminalFamily S.K S.m S.M Horizon → Fin S.K → Finset ↥Λ)
    (hQP : ∀ j g, receiving (terminalPartition S Horizon j g) false = QP j g)
    (hQF : ∀ j g, receiving (terminalPartition S Horizon j g) true = QF j g)
    (hQY : ∀ j g, middle (terminalPartition S Horizon j g) = QY j g)
    (s : Fin Horizon) (p : ℝ) :
    let β := fun _ : ↥Λ => Fin q
    let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
    let n := augmentedDimensions (V := ↥Λ) q (fun _ => d)
    let e := augmentedReplicaConfigurationEquiv (V := ↥Λ) q d k
    let ξ : EuclideanSpace ℂ (Config k ι₀) := WithLp.toLp 2 (pre ∘ e)
    let metric := replicaMetric ι₀ (a / 2) k
    let A := fun j g =>
      ((metric (insert (some none) ((QP j g).image fun x => some (some x))))⁻¹ *
        (metric (insert none ((QF j g).image fun x => some (some x))))⁻¹ *
        metric ((QY j g).image fun x => some (some x))) ^ 2
    let p₀ := Set.projIcc (0 : ℝ) 1 zero_le_one p
    let Dfill := S.actualFillData hm hM s.val
    let Dcharge := S.actualChargeData hm hM s.val
    let Tfill := (Dfill.tree p₀).map (fillTerminalIndex S.K S.m S.M Horizon s)
    let Tcharge := (Dcharge.tree p₀).map (chargeTerminalIndex S.K S.m S.M Horizon s)
    ∃ (N : ℕ) (ZO : Matrix (Config k ι₀) (Fin N) ℂ),
      ZOᴴ * ZO = 1 ∧
      symProj (copyPerm ((o : Option (Option ↥Λ)) → ι₀ o) k) =
        (symProj (copyPerm ((v : ↥Λ ⊕ Bool) → Fin (n v)) k)).submatrix e e ∧
      ZO * ZOᴴ = symProj (copyPerm ((o : Option (Option ↥Λ)) → ι₀ o) k) ∧
      let M := fun T : MeanTree (terminalFamily S.K S.m S.M Horizon) =>
        (List.ofFn fun g : Fin S.K => T.eval (fun j => ZOᴴ * A j g * ZO)).prod
      let w := fun T : MeanTree (terminalFamily S.K S.m S.M Horizon) =>
        toEuclideanLin ((M T) ^ (-(1 / 4 : ℝ))) (toEuclideanLin ZOᴴ ξ)
      let v := fun T : MeanTree (terminalFamily S.K S.m S.M Horizon) =>
        toEuclideanLin ZO ((‖w T‖⁻¹ : ℂ) • w T)
      (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) pre = ‖w Tfill‖ ^ 2 ∧
        Transport.filteredVector (Dfill.rootPath n (a / 2) k p) pre ∘ e = (v Tfill).ofLp ∧
        ‖WithLp.toLp 2 (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) pre)‖ =
          ‖v Tfill‖) ∧
      (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) pre = ‖w Tcharge‖ ^ 2 ∧
        Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) pre ∘ e = (v Tcharge).ofLp ∧
        ‖WithLp.toLp 2 (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) pre)‖ =
          ‖v Tcharge‖) := by
  classical
  intro β ι₀ n e ξ metric A p₀ Dfill Dcharge Tfill Tcharge
  obtain ⟨N, ZS, hZS, hZSZS⟩ :=
    (isStarProjection_symProj
      (copyPerm ((v : ↥Λ ⊕ Bool) → Fin (n v)) k)).exists_matrix_range_isometry
  let ZO := ZS.submatrix e (id : Fin N → Fin N)
  have hZO : ZOᴴ * ZO = 1 :=
    Matrix.IsIsometry.reindex ZS hZS e.symm (Equiv.refl (Fin N))
  have hSymm : symProj (copyPerm ((o : Option (Option ↥Λ)) → ι₀ o) k) =
      (symProj (copyPerm ((v : ↥Λ ⊕ Bool) → Fin (n v)) k)).submatrix e e := by
    simpa only [Matrix.reindex_apply, Equiv.symm_symm] using
      (symProj_of_intertwine e.symm
        (φ := copyPerm ((v : ↥Λ ⊕ Bool) → Fin (n v)) k)
        (ψ := copyPerm ((o : Option (Option ↥Λ)) → ι₀ o) k)
        (fun _ _ => funext fun _ => rfl))
  have hZOZO : ZO * ZOᴴ = symProj (copyPerm ((o : Option (Option ↥Λ)) → ι₀ o) k) := by
    simpa only [ZO, Matrix.conjTranspose_submatrix, Equiv.coe_refl] using
      ((Matrix.submatrix_mul_equiv ZS ZSᴴ e (Equiv.refl (Fin N)) e).trans
        (congrArg (fun P : Matrix (Config k (fun v => Fin (n v)))
          (Config k (fun v => Fin (n v))) ℂ => P.submatrix e e) hZSZS)).trans hSymm.symm
  refine ⟨N, ZO, hZO, hSymm, hZOZO, ?_⟩
  intro M w v
  have hroot {Hist : Type} [DecidableEq Hist] {Choice : Hist → Type}
      [∀ hist, DecidableEq (Choice hist)]
      (D : TransportData (↥Λ ⊕ Bool) S.K Hist Choice)
      (hD : D.IsAdmissible) (hcomm : D.CrossBandCommute n (a / 2) k)
      (f : (Σ hist, Option (Choice hist)) → terminalFamily S.K S.m S.M Horizon)
      (hparts : ∀ j g, D.leafPart j g = augmentedPartition (terminalPartition S Horizon (f j) g)) :
      let T := (D.tree p₀).map f
      Transport.filteredNormSq (D.rootPath n (a / 2) k p) pre = ‖w T‖ ^ 2 ∧
        Transport.filteredVector (D.rootPath n (a / 2) k p) pre ∘ e = (v T).ofLp ∧
        ‖WithLp.toLp 2 (Transport.filteredVector (D.rootPath n (a / 2) k p) pre)‖ = ‖v T‖ := by
    intro T
    have hP (j : Σ hist, Option (Choice hist)) (g : Fin S.K) :
        (D.leafPart j g).P.image augmentedSiteEquiv.symm =
          insert (some none) ((QP (f j) g).image fun x => some (some x)) := by
      rw [hparts, augmentedPartition_eq_images]
      simp only [Finset.image_insert, Finset.image_image]
      change insert (some none)
        ((receiving (terminalPartition S Horizon (f j) g) false).image fun x => some (some x)) = _
      rw [hQP]
    have hF (j : Σ hist, Option (Choice hist)) (g : Fin S.K) :
        (D.leafPart j g).F.image augmentedSiteEquiv.symm =
          insert none ((QF (f j) g).image fun x => some (some x)) := by
      rw [hparts, augmentedPartition_eq_images]
      simp only [Finset.image_insert, Finset.image_image]
      change insert none
        ((receiving (terminalPartition S Horizon (f j) g) true).image fun x => some (some x)) = _
      rw [hQF]
    have hY (j : Σ hist, Option (Choice hist)) (g : Fin S.K) :
        (D.leafPart j g).Y.image augmentedSiteEquiv.symm =
          (QY (f j) g).image (fun x => some (some x)) := by
      rw [hparts, augmentedPartition_eq_images]
      simp only [Finset.image_image]
      change (middle (terminalPartition S Horizon (f j) g)).image (fun x => some (some x)) = _
      rw [hQY]
    obtain ⟨_, _, _, hrNorm, hrVec⟩ := rootPath_augmented_compressed_bandProduct q d D hD
      (div_pos ha zero_lt_two).le k N hcomm ZS hZS hZSZS pre hsym p
    have hnormEq : Transport.filteredNormSq (D.rootPath n (a / 2) k p) pre = ‖w T‖ ^ 2 := by
      simpa only [T, MeanTree.eval_map, Function.comp_def, hP, hF, hY, p₀, M, w, A, metric,
        ZO, ξ, e, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp] using! hrNorm
    have hvecEq :
        Transport.filteredVector (D.rootPath n (a / 2) k p) pre ∘ e = (v T).ofLp := by
      have hv0 : Transport.filteredVector (D.rootPath n (a / 2) k p) pre =
          ZS *ᵥ ((‖w T‖⁻¹ : ℂ) • w T).ofLp := by
        simpa only [T, MeanTree.eval_map, Function.comp_def, hP, hF, hY, p₀, M, w, A, metric,
          ZO, ξ, e, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp] using! hrVec
      rw [hv0]
      rfl
    have hvNorm :
        ‖WithLp.toLp 2 (Transport.filteredVector (D.rootPath n (a / 2) k p) pre)‖ = ‖v T‖ := by
      have hn := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).norm_map
        (WithLp.toLp 2 (Transport.filteredVector (D.rootPath n (a / 2) k p) pre))
      exact hn.symm.trans (by
        change ‖WithLp.toLp 2 (Transport.filteredVector (D.rootPath n (a / 2) k p) pre ∘ e)‖ = _
        rw [hvecEq, WithLp.toLp_ofLp])
    exact ⟨hnormEq, hvecEq, hvNorm⟩
  exact
    ⟨hroot Dfill (S.actualFillData_isAdmissible hm hM s.val)
      (S.fillTransportData_crossBandCommute
        (historyMeanTree S.K S.m S.M hm hM s.val) n (div_pos ha zero_lt_two).le k)
      (fillTerminalIndex S.K S.m S.M Horizon s)
      (fun j g => actualFillData_leafPart_terminalPartition S hm hM Horizon s j g),
    hroot Dcharge (S.actualChargeData_isAdmissible hm hM s.val)
      (S.chargeTransportData_crossBandCommute
        (historyMeanTree S.K S.m S.M hm hM s.val)
        (fun _ => chargeChoiceTree S.K S.M hM) n (div_pos ha zero_lt_two).le k)
      (chargeTerminalIndex S.K S.m S.M Horizon s)
      (fun j g => actualChargeData_leafPart_terminalPartition S hm hM Horizon s j g)⟩

private theorem rough_lower_rate_of_finite_copy {K d k : ℕ}
    {a c Cf Sent ε δ τ Nsq : ℝ} (ha : 0 < a) (haSmall : a ≤ 1 / 2)
    (hk : 0 < k) (hCf : 0 ≤ Cf) (hδ : 0 ≤ δ) (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2)
    (h : 2 * (1 / 4 : ℝ) * (K : ℝ) *
        (2 * (a / 2) * (k : ℝ) *
          (2 * Sent - τ * (Real.log ((Fintype.card (Fin d) : ℕ) : ℝ) +
              Real.log ((Fintype.card (Fin d) : ℕ) : ℝ)) -
            (3 + 1 / (2 * (a / 2))) * Real.binEntropy τ - δ / τ * max 0 (2 * Sent)) -
          (2 * |Real.log ((k : ℝ) + 1) + c * Real.log ((k : ℝ) + 2) + 2 * (a / 2) * ε| +
            |Real.log (((k : ℝ) + 2) ^ (-Cf) / 2)| + Real.log 2 + Real.log (3 / 2))) ≤
      -Real.log Nsq) :
    let r := Real.log ((k : ℝ) + 1) + c * Real.log ((k : ℝ) + 2) + a * ε
    let remainder := ((K : ℝ) / 2 * (2 * |r| + Cf * Real.log ((k : ℝ) + 2) +
      2 * Real.log 2 + Real.log (3 / 2))) / (k : ℝ)
    ((a * (K : ℝ)) / 4) *
        (4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
          3 * (δ / τ) * max 0 (2 * Sent)) - remainder ≤
      -Real.log Nsq / (k : ℝ) := by
  intro r remainder
  have hfloor : |Real.log (((k : ℝ) + 2) ^ (-Cf) / 2)| =
      Cf * Real.log ((k : ℝ) + 2) + Real.log 2 := by
    rw [Real.log_div
        (Real.rpow_pos_of_pos
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_two) (-Cf)).ne'
        two_ne_zero,
      Real.log_rpow (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_two),
      neg_mul, sub_eq_add_neg, ← neg_add, abs_neg,
      abs_of_nonneg (add_nonneg
        (mul_nonneg hCf (Real.log_nonneg
          (one_le_two.trans (le_add_of_nonneg_left (Nat.cast_nonneg k)))))
        (Real.log_nonneg one_le_two))]
  have hcoefficient := mul_le_mul_of_nonneg_left
    (Real.rough_lower_coefficient_three Sent (Real.log (d : ℝ))
      (Real.binEntropy τ) δ τ a (Real.log_natCast_nonneg d)
      (Real.binEntropy_nonneg hτ.le (hτhalf.trans (by norm_num)))
      hδ hτ ha haSmall)
    (show 0 ≤ a * (K : ℝ) / 4 from div_nonneg
      (mul_nonneg ha.le (Nat.cast_nonneg K)) (by norm_num))
  have hdiv :
      (2 * (1 / 4 : ℝ) * (K : ℝ) *
        (a * (k : ℝ) *
          (2 * Sent - τ * (Real.log (d : ℝ) + Real.log (d : ℝ)) -
            (3 + 1 / a) * Real.binEntropy τ - δ / τ * max 0 (2 * Sent)) -
          (2 * |r| + (Cf * Real.log ((k : ℝ) + 2) + Real.log 2) +
            Real.log 2 + Real.log (3 / 2)))) / (k : ℝ) ≤
          -Real.log Nsq / (k : ℝ) := by
    simpa only [Fintype.card_fin, mul_div_cancel₀ a (two_ne_zero : (2 : ℝ) ≠ 0), hfloor, r]
      using div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k)
  have hnormalize (u : ℝ) :
      (2 * (1 / 4 : ℝ) * (K : ℝ) *
        (a * (k : ℝ) * u -
          (2 * |r| + (Cf * Real.log ((k : ℝ) + 2) + Real.log 2) +
            Real.log 2 + Real.log (3 / 2)))) / (k : ℝ) =
        (a * (K : ℝ)) / 4 * (2 * u) - remainder := by
    dsimp only [remainder]
    field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hk)]
    ring
  rw [hnormalize] at hdiv
  simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using
    (sub_le_sub_right hcoefficient remainder).trans hdiv

open Classical in
/-- The actual finite-copy rough lower comparison at total weight W = a K.
The positive part retains arbitrary entropy parameter Sent.
Source: area-law manuscript, 07-comparators.tex, lines 97--169 and 585--651;
08-scanner.tex, Proposition 9.2, lines 349--397. -/
theorem exists_actualScan_rough_lower_norm_of_weight
    {Λ : Finset (ℤ × ℤ)} {q d R : ℕ} {J : ℝ} [NeZero q] [NeZero d]
    [LinearOrder (AdmissibleSupport Λ R)] (Kband : ℕ)
    (a : ℝ) (ha : 0 < a) (haSmall : a ≤ 1 / 2) :
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      ∀ (S : CollarScan ↥Λ (AdmissibleSupport Λ R)), S.K = Kband →
      ∀ (hm : 0 < S.m) (hM : 0 < S.M) (Horizon : ℕ)
        (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
            (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (Δ : ℝ) (L : ℕ)
        (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (e₀ gap : ℝ),
      ‖Ωt‖ = 1 →
      ((∑ i, S.truncatedEnergyTerm h Ω J Δ L i) - (e₀ : ℂ) • 1 -
        (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef →
      0 < gap →
      let W := a * (Kband : ℝ)
      let n := augmentedDimensions (V := ↥Λ) q (fun _ => d)
      ∀ (pre : (k : ℕ) → Config k (fun v => Fin (n v)) → ℂ)
        (k : ℕ), 0 < k → pre k ≠ 0 → ‖WithLp.toLp 2 (pre k)‖ ≤ 1 →
      symProj (copyPerm ((v : ↥Λ ⊕ Bool) → Fin (n v)) k) *ᵥ pre k = pre k →
      ∀ (ell : IrrepLabel (Equiv.Perm (Fin k))) (Sent ε : ℝ),
      let β := fun _ : ↥Λ => Fin q
      let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
      let e := augmentedReplicaConfigurationEquiv (V := ↥Λ) q d k
      labelProj (subsystemPerm k ι₀ {some none}) ell *ᵥ (pre k ∘ e) = pre k ∘ e →
      labelProj (subsystemPerm k ι₀ {none}) ell *ᵥ (pre k ∘ e) = pre k ∘ e →
      2 * (k : ℝ) * Sent - ε ≤ Real.log ell.dim + Real.log ell.dim →
      let r := Real.log ((k : ℝ) + 1) + c * Real.log ((k : ℝ) + 2) + a * ε
      let remainder := ((Kband : ℝ) / 2 * (2 * |r| + Cf * Real.log ((k : ℝ) + 2) +
        2 * Real.log 2 + Real.log (3 / 2))) / (k : ℝ)
      let lower := fun (Nsq μ : ℝ) =>
        0 < Nsq ∧ 0 ≤ (μ - e₀) / gap ∧
          ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
            (W / 4) *
                (4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                  3 * (((μ - e₀) / gap) / τ) * max 0 (2 * Sent)) - remainder ≤
                -Real.log Nsq / (k : ℝ)
      ∀ (s : Fin Horizon) (p : ℝ),
        let Dfill := S.actualFillData hm hM s.val
        let Dcharge := S.actualChargeData hm hM s.val
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) (pre k))
            ((S.actualFillScanRound hm hM s.val n
              (S.actualEnergyTerms h Ω J Δ L (fun _ => d)) a pre).meanEnergy k p)) ∧
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) (pre k))
            ((S.actualChargeScanRound hm hM s.val n
              (S.actualEnergyTerms h Ω J Δ L (fun _ => d)) a pre).meanEnergy k p)) := by
  classical
  obtain ⟨c, Cf, hc, hCf, hlower⟩ :=
    exists_replicaMetric_symProj_bandProduct_rough_lower_norm
      (fun _ : ↥Λ => Fin q) (Fin d) (Fin d)
      (div_pos ha zero_lt_two) (by linarith only [haSmall])
  refine ⟨c, Cf, hc, hCf, ?_⟩
  intro S hSK hm hM Horizon h hh hhJ Ω Δ L Ωt e₀ gap hΩt hgap hgap_pos W n
    pre k hk hpre hprenorm hsym ell Sent ε β ι₀ e hC hR hlabel r remainder lower
    s p Dfill Dcharge
  subst Kband
  let σ := terminalPartition S Horizon
  let Q := fun j g => receiving (σ j g) false
  let Y := fun j g => middle (σ j g)
  obtain ⟨hdisj, hnest, hfar⟩ := terminalPartition_geometry S Horizon
  obtain ⟨N, ZO, hZO, hSymm, hZOZO, ⟨hfNorm, hfVec, hfVNorm⟩, ⟨hcNorm, hcVec, hcVNorm⟩⟩ :=
    actualScan_root_compressed_bandProduct S hm hM Horizon a ha k (pre k) hsym
      Q (fun j g => (Q j g ∪ Y j g)ᶜ) Y (fun _ _ => rfl) hfar (fun _ _ => rfl) s p
  obtain ⟨hξ, hξnorm, hsymO⟩ :=
    augmented_prevector_pullback q d k (pre k) hpre hprenorm hsym hSymm
  have hest (T : MeanTree (terminalFamily S.K S.m S.M Horizon)) :=
    hlower k N hk (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) Ωt.ofLp e₀ gap
      hgap hΩt hgap_pos ZO hZO hZOZO (terminalFamily S.K S.m S.M Horizon) S.K Q Y hdisj hnest
      T ell ell Sent ε (1 / 4 : ℝ) hlabel (by norm_num)
      (WithLp.toLp 2 (pre k ∘ e)) hξ hξnorm hsymO hC hR
  obtain ⟨hfwne, hfvnorm, hfδ, hfrate⟩ := hest _
  obtain ⟨hcwne, hcvnorm, hcδ, hcrate⟩ := hest _
  refine ⟨⟨hfVNorm.trans hfvnorm, ?_⟩, ⟨hcVNorm.trans hcvnorm, ?_⟩⟩
  · rw [hfNorm, S.actualFillScanRound_meanEnergy_eq_globalReplicaMeanHamiltonian
      hm hM s.val h Ω Δ L a pre k p]
    dsimp only
    rw [hfVec]
    exact ⟨sq_pos_of_pos (norm_pos_iff.mpr hfwne), hfδ, fun τ hτ hτhalf =>
      rough_lower_rate_of_finite_copy ha haSmall hk hCf hfδ hτ hτhalf (hfrate τ hτ hτhalf)⟩
  · rw [hcNorm, S.actualChargeScanRound_meanEnergy_eq_globalReplicaMeanHamiltonian
      hm hM s.val h Ω Δ L a pre k p]
    dsimp only
    rw [hcVec]
    exact ⟨sq_pos_of_pos (norm_pos_iff.mpr hcwne), hcδ, fun τ hτ hτhalf =>
      rough_lower_rate_of_finite_copy ha haSmall hk hCf hcδ hτ hτhalf (hcrate τ hτ hτhalf)⟩

open Classical in
/-- The finite-copy rough lower estimate at total band weight four for the
literal actual fill and charge roots and their actual normalized energies.
The same supplied physical state, prevector and auxiliary label are retained.
Source: `07-comparators.tex`, lines 153--169 and 585--651;
`08-scanner.tex`, lines 371--384, 416--451 and 755--769, adc7f124. -/
theorem exists_actualScan_rough_lower_norm
    {Λ : Finset (ℤ × ℤ)} {q d R : ℕ} {J : ℝ} [NeZero q] [NeZero d]
    [LinearOrder (AdmissibleSupport Λ R)] (Kband : ℕ) (hKband : 8 ≤ Kband) :
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      ∀ (S : CollarScan ↥Λ (AdmissibleSupport Λ R)), S.K = Kband →
      ∀ (hm : 0 < S.m) (hM : 0 < S.M) (Horizon : ℕ)
        (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
            (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (Δ : ℝ) (L : ℕ)
        (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (e₀ gap : ℝ),
      ‖Ωt‖ = 1 →
      ((∑ i, S.truncatedEnergyTerm h Ω J Δ L i) - (e₀ : ℂ) • 1 -
        (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef →
      0 < gap →
      let a := 4 / (Kband : ℝ)
      let n := augmentedDimensions (V := ↥Λ) q (fun _ => d)
      ∀ (pre : (k : ℕ) → Config k (fun v => Fin (n v)) → ℂ)
        (k : ℕ), 0 < k → pre k ≠ 0 → ‖WithLp.toLp 2 (pre k)‖ ≤ 1 →
      symProj (copyPerm ((v : ↥Λ ⊕ Bool) → Fin (n v)) k) *ᵥ pre k = pre k →
      ∀ (ell : IrrepLabel (Equiv.Perm (Fin k))) (Sent ε : ℝ),
      let β := fun _ : ↥Λ => Fin q
      let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
      let e := augmentedReplicaConfigurationEquiv (V := ↥Λ) q d k
      labelProj (subsystemPerm k ι₀ {some none}) ell *ᵥ (pre k ∘ e) = pre k ∘ e →
      labelProj (subsystemPerm k ι₀ {none}) ell *ᵥ (pre k ∘ e) = pre k ∘ e →
      2 * (k : ℝ) * Sent - ε ≤ Real.log ell.dim + Real.log ell.dim →
      let r := Real.log ((k : ℝ) + 1) + c * Real.log ((k : ℝ) + 2) + a * ε
      let remainder := ((Kband : ℝ) / 2 * (2 * |r| + Cf * Real.log ((k : ℝ) + 2) +
        2 * Real.log 2 + Real.log (3 / 2))) / (k : ℝ)
      let lower := fun (Nsq μ : ℝ) =>
        0 < Nsq ∧ 0 ≤ (μ - e₀) / gap ∧
          ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
            4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
              3 * (((μ - e₀) / gap) / τ) * max 0 (2 * Sent) - remainder ≤
                -Real.log Nsq / (k : ℝ)
      ∀ (s : Fin Horizon) (p : ℝ),
        let Dfill := S.actualFillData hm hM s.val
        let Dcharge := S.actualChargeData hm hM s.val
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) (pre k))
            ((S.actualFillScanRound hm hM s.val n
              (S.actualEnergyTerms h Ω J Δ L (fun _ => d)) a pre).meanEnergy k p)) ∧
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) (pre k))
            ((S.actualChargeScanRound hm hM s.val n
              (S.actualEnergyTerms h Ω J Δ L (fun _ => d)) a pre).meanEnergy k p)) := by
  have hKpos : (0 : ℝ) < Kband := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 8) hKband)
  have ha : 0 < (4 : ℝ) / Kband := div_pos (by norm_num) hKpos
  have haSmall : (4 : ℝ) / Kband ≤ 1 / 2 := (div_le_iff₀ hKpos).mpr (by
    have hK8 : (8 : ℝ) ≤ Kband := by exact_mod_cast hKband
    linarith)
  simpa only [div_mul_cancel₀ (4 : ℝ) (ne_of_gt hKpos),
    div_self (by norm_num : (4 : ℝ) ≠ 0), _root_.one_mul] using
    exists_actualScan_rough_lower_norm_of_weight (Λ := Λ) (q := q) (d := d)
      (R := R) (J := J) Kband (4 / (Kband : ℝ)) ha haSmall

open Classical in
/-- The same supplied physical prevector and labels satisfy the rough lower
comparison at every actual fill and charge point, with a common vanishing remainder.
Source: area-law manuscript, 07-comparators.tex, lines 97--169, 255--281 and
585--651; 08-scanner.tex, Proposition 9.2, lines 349--397. -/
theorem exists_actualScan_suppliedPrevector_rough_lower_of_weight
    {Λ : Finset (ℤ × ℤ)} {q d R : ℕ} {J : ℝ} [NeZero q] [NeZero d]
    [LinearOrder (AdmissibleSupport Λ R)] (Kband : ℕ)
    (a : ℝ) (ha : 0 < a) (haSmall : a ≤ 1 / 2) :
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      ∀ (S : CollarScan ↥Λ (AdmissibleSupport Λ R)), S.K = Kband →
      ∀ (hm : 0 < S.m) (hM : 0 < S.M)
        (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
            (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (Δ : ℝ) (L : ℕ)
        (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (e₀ gap : ℝ),
      ‖Ωt‖ = 1 →
      ((∑ i, S.truncatedEnergyTerm h Ω J Δ L i) - (e₀ : ℂ) • 1 -
        (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef →
      0 < gap →
      ∀ (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) (Sent : ℝ),
      (∀ k : ℕ, 0 < k →
        let β := fun _ : ↥Λ => Fin q
        let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
          globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
        ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) →
      Asymptotics.IsLittleO atTop
        (fun k : ℕ => Real.log (ell k).dim - (k : ℝ) * Sent)
        (fun k : ℕ => (k : ℝ)) →
      let W := a * (Kband : ℝ)
      let n := augmentedDimensions (V := ↥Λ) q (fun _ => d)
      let pre : (k : ℕ) → Config k (fun v => Fin (n v)) → ℂ := fun k =>
        replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
      Tendsto (roughLowerRemainderAtWeight Kband a c Cf ell Sent) atTop (𝓝 0) ∧
      ∀ k : ℕ, 0 < k → ∀ (s : Fin (S.n * S.m)) (p : ℝ),
        let lower := fun (Nsq μ : ℝ) =>
          0 < Nsq ∧ 0 ≤ (μ - e₀) / gap ∧
            ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
              (W / 4) *
                  (4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                    3 * (((μ - e₀) / gap) / τ) * max 0 (2 * Sent)) -
                  roughLowerRemainderAtWeight Kband a c Cf ell Sent k ≤
                    -Real.log Nsq / (k : ℝ)
        let Dfill := S.actualFillData hm hM s.val
        let Dcharge := S.actualChargeData hm hM s.val
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) (pre k))
            ((S.actualFillScanRound hm hM s.val n
              (S.actualEnergyTerms h Ω J Δ L (fun _ => d)) a pre).meanEnergy k p)) ∧
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) (pre k))
            ((S.actualChargeScanRound hm hM s.val n
              (S.actualEnergyTerms h Ω J Δ L (fun _ => d)) a pre).meanEnergy k p)) := by
  classical
  obtain ⟨c, Cf, hc, hCf, hlower⟩ :=
    exists_actualScan_rough_lower_norm_of_weight (Λ := Λ) (q := q) (d := d) (R := R) (J := J)
      Kband a ha haSmall
  refine ⟨c, Cf, hc, hCf, ?_⟩
  intro S hSK hm hM h hh hhJ Ω Δ L Ωt e₀ gap hΩt hgap hgap_pos ell Sent hpre hdim
    W n pre
  refine ⟨tendsto_roughLowerRemainderAtWeight_of_label_dimension ell Sent hdim Kband a c Cf, ?_⟩
  intro k hk s p lower Dfill Dcharge
  obtain ⟨hprenonzero, hprenorm, hsym, hC, hR⟩ :=
    suppliedPrevector_augmented_properties q d k Ωt (ell k) (hpre k hk)
  simpa only [roughLowerRemainderAtWeight] using!
    hlower S hSK hm hM (S.n * S.m) h hh hhJ Ω Δ L Ωt e₀ gap hΩt hgap hgap_pos
      pre k hk hprenonzero hprenorm hsym
      (ell k) Sent (labelDimensionDefect ell Sent k) hC hR
      (labelDimensionDefect_label_bound ell Sent k).right s p

open Classical in
/-- The coefficient-three rough lower estimate for the same supplied physical
sequence, with a vanishing replica remainder common to every actual round and
interpolation. The polynomial constants are chosen before the scanner and state.
Source: `07-comparators.tex`, lines 130--169, 255--281 and 585--651;
`08-scanner.tex`, lines 400--474 and 755--769, adc7f124. -/
theorem exists_actualScan_suppliedPrevector_rough_lower
    {Λ : Finset (ℤ × ℤ)} {q d R : ℕ} {J : ℝ} [NeZero q] [NeZero d]
    [LinearOrder (AdmissibleSupport Λ R)] (Kband : ℕ) (hKband : 8 ≤ Kband) :
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      ∀ (S : CollarScan ↥Λ (AdmissibleSupport Λ R)), S.K = Kband →
      ∀ (hm : 0 < S.m) (hM : 0 < S.M)
        (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
            (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (Δ : ℝ) (L : ℕ)
        (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (e₀ gap : ℝ),
      ‖Ωt‖ = 1 →
      ((∑ i, S.truncatedEnergyTerm h Ω J Δ L i) - (e₀ : ℂ) • 1 -
        (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef →
      0 < gap →
      ∀ (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) (Sent : ℝ),
      (∀ k : ℕ, 0 < k →
        let β := fun _ : ↥Λ => Fin q
        let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
          globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
        ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) →
      Asymptotics.IsLittleO atTop
        (fun k : ℕ => Real.log (ell k).dim - (k : ℝ) * Sent)
        (fun k : ℕ => (k : ℝ)) →
      let a := 4 / (Kband : ℝ)
      let _β := fun _ : ↥Λ => Fin q
      let n := augmentedDimensions (V := ↥Λ) q (fun _ => d)
      let pre : (k : ℕ) → Config k (fun v => Fin (n v)) → ℂ := fun k =>
        replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
      Tendsto (roughLowerRemainder Kband c Cf ell Sent) atTop (𝓝 0) ∧
      ∀ k : ℕ, 0 < k → ∀ (s : Fin (S.n * S.m)) (p : ℝ),
        let lower := fun (Nsq μ : ℝ) =>
          0 < Nsq ∧ 0 ≤ (μ - e₀) / gap ∧
            ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
              4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                3 * (((μ - e₀) / gap) / τ) * max 0 (2 * Sent) -
                  roughLowerRemainder Kband c Cf ell Sent k ≤
                    -Real.log Nsq / (k : ℝ)
        let Dfill := S.actualFillData hm hM s.val
        let Dcharge := S.actualChargeData hm hM s.val
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) (pre k))
            ((S.actualFillScanRound hm hM s.val n
              (S.actualEnergyTerms h Ω J Δ L (fun _ => d)) a pre).meanEnergy k p)) ∧
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) (pre k))
            ((S.actualChargeScanRound hm hM s.val n
              (S.actualEnergyTerms h Ω J Δ L (fun _ => d)) a pre).meanEnergy k p)) := by
  have hKpos : (0 : ℝ) < Kband := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 8) hKband)
  simpa only [roughLowerRemainder, roughLowerRemainderAtWeight,
    div_mul_cancel₀ (4 : ℝ) (ne_of_gt hKpos),
    div_self (by norm_num : (4 : ℝ) ≠ 0), _root_.one_mul] using!
    exists_actualScan_suppliedPrevector_rough_lower_of_weight
      (Λ := Λ) (q := q) (d := d) (R := R) (J := J) Kband (4 / (Kband : ℝ))
      (div_pos (by norm_num) hKpos)
      ((div_le_iff₀ hKpos).mpr (by
        have hK8 : (8 : ℝ) ≤ Kband := by exact_mod_cast hKband
        linarith))

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end
