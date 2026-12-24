/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Statuses.ActualEnergyTerms
public import QICLean.ManyBody.Replica.Configuration.RegionalFiveFactorCoordinates
public import QICLean.Representation.TensorPower.ReplicaMeanIdentityExtension
public import QICLean.ManyBody.Replica.LowDefect.LowDefectCoordinateCovariance
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Logic.Equiv.Prod
public import QICLean.ManyBody.Replica.Label.SubsystemTransport
public import QICLean.ManyBody.Replica.Metric.Metric
public import QICLean.ManyBody.Replica.LowDefect.RegionalLowDefectMass

/-!
# Coordinates for the same augmented replica energy

The two descriptions adjoin C on the near side and R on the far side.
The physical site v corresponds to some (some v), C to some none and R
to none in the option description; their sum-description coordinates are
inl v, inr false and inr true, respectively. The operator is the same
physical matrix extended by the two auxiliary identities.

Source: OpenAI, A two-dimensional area law from a global spectral gap,
06-transport.tex, lines 335–358, and 07-comparators.tex, lines 130–153
and 421–438, revision adc7f1241b42e322a6451854ab7e4b4c146bf78a.
The identities below compare the site coordinates and the copy-mean
operator. They apply to an arbitrary physical matrix. The auxiliary
registers C and R share one dimension d because the source pairs them by
the Bell vector `Bell_CR = d_*^{-1/2} ∑_{i ∈ E} |i⟩_C |i⟩_R` on a common
label set E (07-comparators.tex, line 89); the general `augmentedDimensions`
with independent auxiliary dimensions is not needed at this step.

It also contains the following results.

* `TNLean.PEPS.AreaLaw.Scan.augmentedReplicaConfigurationEquiv_subsystemPerm`,
  `TNLean.PEPS.AreaLaw.Scan.replicaMetric_submatrix_augmentedReplicaConfigurationEquiv`: replica
  metrics in the same augmented site coordinates.
* `TNLean.PEPS.AreaLaw.Scan.copyMean_augmentOperator_eq_globalReplicaMeanHamiltonian`,
  `TNLean.PEPS.AreaLaw.Scan.star_dotProduct_copyMean_augmentOperator`: the global replica energy in
  the scanner coordinates.
-/

@[expose] public section

section AugmentedEnergyCoordinates

noncomputable section
open TensorPower Entropy
open scoped Kronecker

namespace TNLean.PEPS.AreaLaw.Scan

variable {V : Type}

/-- The physical sites and the two auxiliary sites, with C=false and R=true.
The maps are some(some v) ↦ inl v, some none ↦ inr false, none ↦ inr true.
Source: 06-transport.tex, lines 335–358; 07-comparators.tex, lines 130–153,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a. -/
def augmentedSiteEquiv : Option (Option V) ≃ V ⊕ Bool :=
  (Equiv.optionEquivSumPUnit.{0, 0} (Option V)).trans
    (((Equiv.optionEquivSumPUnit.{0, 0} V).sumCongr (Equiv.refl PUnit.{1})).trans
      ((Equiv.sumAssoc V PUnit.{1} PUnit.{1}).trans
        ((Equiv.refl V).sumCongr Equiv.boolEquivPUnitSumPUnit.{0, 0}.symm)))

/-- The one-copy configuration equivalence for two auxiliary registers of
the same selected dimension d: reindex the sites along `augmentedSiteEquiv`,
which preserves the physical coordinate and places C before R, and identify
each fibre. No auxiliary basis is changed.
Source: 06-transport.tex, lines 335–358; 07-comparators.tex, lines 130–153,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a. -/
def augmentedConfigurationEquiv (q d : ℕ) :
    ((s : Option (Option V)) →
      addedSiteSpace (addedSiteSpace (fun _ : V => Fin q) (Fin d)) (Fin d) s) ≃
      (∀ v, Fin ((augmentedDimensions (V := V) q (fun _ => d)) v)) :=
  (Equiv.piCongrLeft' _ augmentedSiteEquiv).trans
    (Equiv.piCongrRight fun s =>
      match s with
      | Sum.inl _ => Equiv.refl (Fin q)
      | Sum.inr false => Equiv.refl (Fin d)
      | Sum.inr true => Equiv.refl (Fin d))

/-- Apply the same one-copy identification independently on every replica.
The physical coordinates, C and R are retained at every copy, also when k=0.
Source: 07-comparators.tex, lines 130–153 and 421–438,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a. -/
def augmentedReplicaConfigurationEquiv (q d k : ℕ) :
    Config k
      (addedSiteSpace (addedSiteSpace (fun _ : V => Fin q) (Fin d)) (Fin d)) ≃
      Config k (fun s => Fin (augmentedDimensions (V := V) q (fun _ => d) s)) :=
  Equiv.arrowCongr (Equiv.refl (Fin k)) (augmentedConfigurationEquiv q d)

/-- The physical coordinate is retained.
Source: OpenAI area-law manuscript, 07-comparators.tex, lines 130–153,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a. -/
theorem augmentedConfigurationEquiv_apply_physical (q d : ℕ)
    (x : (s : Option (Option V)) →
      addedSiteSpace (addedSiteSpace (fun _ : V => Fin q) (Fin d)) (Fin d) s)
    (v : V) : augmentedConfigurationEquiv q d x (Sum.inl v) = x (some (some v)) := by
  rfl

/-- The C coordinate is the false auxiliary site.
Source: OpenAI area-law manuscript, 07-comparators.tex, lines 130–153,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a. -/
theorem augmentedConfigurationEquiv_apply_C (q d : ℕ)
    (x : (s : Option (Option V)) →
      addedSiteSpace (addedSiteSpace (fun _ : V => Fin q) (Fin d)) (Fin d) s) :
    augmentedConfigurationEquiv q d x (Sum.inr false) = x (some none) := by
  rfl

/-- The R coordinate is the true auxiliary site.
Source: OpenAI area-law manuscript, 07-comparators.tex, lines 130–153,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a. -/
theorem augmentedConfigurationEquiv_apply_R (q d : ℕ)
    (x : (s : Option (Option V)) →
      addedSiteSpace (addedSiteSpace (fun _ : V => Fin q) (Fin d)) (Fin d) s) :
    augmentedConfigurationEquiv q d x (Sum.inr true) = x none := by
  rfl

variable [Fintype V] [DecidableEq V]

/-- The sum-site configuration in the original physical,C,R copy order.
Source: 07-comparators.tex, lines 421–438, revision
adc7f1241b42e322a6451854ab7e4b4c146bf78a. -/
def augmentedSumReplicaCopiesEquiv (q d k : ℕ) :
    Config k (fun s => Fin (augmentedDimensions (V := V) q (fun _ => d) s)) ≃
      (Fin k → (V → Fin q)) × ((Fin k → Fin d) × (Fin k → Fin d)) :=
  (augmentedReplicaConfigurationEquiv q d k).symm.trans
    (globalReplicaCopiesEquiv (fun _ : V => Fin q) (Fin d) (Fin d) k)

omit [DecidableEq V] in
/-- The physical replica mean extended by the identities on C and R,
expressed in the scanner coordinates. The equality also holds at k = 0,
where the normalized replica sum is zero.
Source: 06-transport.tex, lines 335–358; 07-comparators.tex, lines 421–438,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a. -/
theorem copyMean_augmentOperator_eq_replicaHamiltonian_kronecker
    (q d k : ℕ) (H : Matrix (V → Fin q) (V → Fin q) ℂ) :
    copyMean (augmentedDimensions (V := V) q (fun _ => d)) k
        (augmentOperator q (fun _ => d) H) =
      (((k : ℂ)⁻¹ • Matrix.replicaHamiltonian H k) ⊗ₖ
        (1 : Matrix ((Fin k → Fin d) × (Fin k → Fin d))
          ((Fin k → Fin d) × (Fin k → Fin d)) ℂ)).submatrix
        (augmentedSumReplicaCopiesEquiv q d k)
        (augmentedSumReplicaCopiesEquiv q d k) := by
  simp only [copyMean, TensorPower.siteOp_eq_piKronecker]
  change (k : ℂ)⁻¹ • Matrix.replicaHamiltonian (augmentOperator q (fun _ => d) H) k = _
  rw [augmentOperator]
  let e : (∀ v, Fin ((augmentedDimensions (V := V) q (fun _ => d)) v)) ≃
      (V → Fin q) × (Bool → Fin d) :=
    Equiv.sumPiEquivProdPi
      (fun v : V ⊕ Bool => Fin (augmentedDimensions q (fun _ => d) v))
  change (k : ℂ)⁻¹ • Matrix.replicaHamiltonian
    ((H ⊗ₖ (1 : Matrix (Bool → Fin d) (Bool → Fin d) ℂ)).submatrix e e) k = _
  have hcov := Matrix.replicaHamiltonian_submatrix_equiv
    (H ⊗ₖ (1 : Matrix (Bool → Fin d) (Bool → Fin d) ℂ)) e.symm k
  simp only [Equiv.symm_symm] at hcov
  rw [hcov]
  have hmean := TensorPower.replicaMean_kronecker_one (B := Bool → Fin d) H k
  simp only [TensorPower.siteOp_eq_piKronecker] at hmean
  change (k : ℂ)⁻¹ • Matrix.replicaHamiltonian
      (H ⊗ₖ (1 : Matrix (Bool → Fin d) (Bool → Fin d) ℂ)) k =
    (((k : ℂ)⁻¹ • Matrix.replicaHamiltonian H k) ⊗ₖ
      (1 : Matrix (Fin k → Bool → Fin d) (Fin k → Bool → Fin d) ℂ)).submatrix
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => V → Fin q)
          (fun _ => Bool → Fin d))
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => V → Fin q)
          (fun _ => Bool → Fin d)) at hmean
  change ((k : ℂ)⁻¹ • Matrix.replicaHamiltonian
    (H ⊗ₖ (1 : Matrix (Bool → Fin d) (Bool → Fin d) ℂ)) k).submatrix
      ((Equiv.refl (Fin k)).arrowCongr e.symm).symm
      ((Equiv.refl (Fin k)).arrowCongr e.symm).symm = _
  rw [hmean]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  change ((k : ℂ)⁻¹ • Matrix.replicaHamiltonian H k)
      (fun j v => x j (Sum.inl v)) (fun j v => y j (Sum.inl v)) *
      (if (fun j b => x j (Sum.inr b)) = (fun j b => y j (Sum.inr b)) then 1 else 0) =
    ((k : ℂ)⁻¹ • Matrix.replicaHamiltonian H k)
      (fun j v => x j (Sum.inl v)) (fun j v => y j (Sum.inl v)) *
      (if ((fun j => x j (Sum.inr false)), (fun j => x j (Sum.inr true))) =
        ((fun j => y j (Sum.inr false)), (fun j => y j (Sum.inr true))) then 1 else 0)
  simp only [Prod.mk.injEq, funext_iff, Bool.forall_bool, forall_and]

end TNLean.PEPS.AreaLaw.Scan

end

end AugmentedEnergyCoordinates

section AugmentedReplicaMetricCoordinates

/-!
## Replica metrics in the same augmented site coordinates

The physical sites, near auxiliary site C and far auxiliary site R have two
descriptions. The coordinate equivalence used for the augmented energy also
transports every subsystem permutation and replica metric. The metric weights
retain the dimension of the whole one-copy system.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`05-replicas.tex`, `replicas:w-definition`; `06-transport.tex`, lines 335--358;
`07-comparators.tex`, lines 130--153, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

open TensorPower PermutationRepresentation Matrix

noncomputable section

namespace TNLean.PEPS.AreaLaw.Scan

variable {V : Type} [DecidableEq V]

local notation "ιO" q:max d:max =>
  addedSiteSpace (addedSiteSpace (fun _ : V => Fin q) (Fin d)) (Fin d)
local notation "ιS" q:max d:max =>
  fun s : V ⊕ Bool => Fin (augmentedDimensions q (fun _ => d) s)

/-- The same one-copy coordinate identification transports permutations of
any subsystem. The near auxiliary site is C=false and the far auxiliary
site is R=true. Source: area-law manuscript, `05-replicas.tex`, lines 24--27;
`06-transport.tex`, lines 335--358; `07-comparators.tex`, lines 130--153,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem augmentedReplicaConfigurationEquiv_subsystemPerm
    (q d k : ℕ) (Q : Finset (Option (Option V)))
    (σ : Equiv.Perm (Fin k)) (x : Config k (ιO q d)) :
    augmentedReplicaConfigurationEquiv q d k
        (subsystemPerm k (ιO q d) Q σ x) =
      subsystemPerm k (ιS q d) (Q.image augmentedSiteEquiv) σ
        (augmentedReplicaConfigurationEquiv q d k x) := by
  classical
  funext j s
  simp only [augmentedReplicaConfigurationEquiv, Equiv.arrowCongr_apply,
    Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply, subsystemPerm_apply]
  rcases s with v | (_ | _)
  · simp only [augmentedConfigurationEquiv_apply_physical, subsystemPerm_apply,
      (show Sum.inl v ∈ Q.image augmentedSiteEquiv ↔ some (some v) ∈ Q from
        (augmentedSiteEquiv (V := V)).injective.mem_finset_image
          (s := Q) (a := some (some v)))]
    rfl
  all_goals
    simp only [augmentedConfigurationEquiv_apply_C, augmentedConfigurationEquiv_apply_R,
      subsystemPerm_apply,
      (show Sum.inr false ∈ Q.image augmentedSiteEquiv ↔ some none ∈ Q from
        (augmentedSiteEquiv (V := V)).injective.mem_finset_image
          (s := Q) (a := some none)),
      (show Sum.inr true ∈ Q.image augmentedSiteEquiv ↔ none ∈ Q from
        (augmentedSiteEquiv (V := V)).injective.mem_finset_image
          (s := Q) (a := none))]
    rfl

variable [Fintype V]

/-- Changing the names of the physical and auxiliary sites preserves the
replica metric with its original full-system dimension. The scalar parameter
is arbitrary, and no nonempty-coordinate assumption is required. Source:
area-law manuscript, `05-replicas.tex`, `replicas:w-definition`;
`06-transport.tex`, lines 335--358; `07-comparators.tex`, lines 130--153,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem replicaMetric_submatrix_augmentedReplicaConfigurationEquiv
    (q d k : ℕ) (t : ℝ) (Q : Finset (Option (Option V))) :
    replicaMetric (ιS q d) t k (Q.image augmentedSiteEquiv) =
      (replicaMetric (ιO q d) t k Q).submatrix
        (augmentedReplicaConfigurationEquiv q d k).symm
        (augmentedReplicaConfigurationEquiv q d k).symm := by
  classical
  -- The two one-copy descriptions have the same dimension `d`, so the common
  -- label weight is unchanged.
  have hdim : replicaDim (ιS q d) = replicaDim (ιO q d) :=
    Fintype.card_congr (augmentedConfigurationEquiv q d).symm
  have hw : replicaLabelWeight (ιS q d) t (k := k) =
      replicaLabelWeight (ιO q d) t (k := k) := by
    funext l
    simp only [replicaLabelWeight]
    rw [hdim]
  -- The coordinate equivalence intertwines the two subsystem permutations, so
  -- it reindexes every label projector.
  have key : ∀ l : IrrepLabel (Equiv.Perm (Fin k)),
      labelProj (subsystemPerm k (ιS q d) (Q.image augmentedSiteEquiv)) l =
        reindex (augmentedReplicaConfigurationEquiv q d k)
          (augmentedReplicaConfigurationEquiv q d k)
          (labelProj (subsystemPerm k (ιO q d) Q) l) := fun l =>
    labelProj_of_intertwine (augmentedReplicaConfigurationEquiv q d k)
      (fun σ x => (augmentedReplicaConfigurationEquiv_subsystemPerm q d k Q σ x).symm) l
  simp only [replicaMetric, labelObservable, hw]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [key l, reindex_apply, Matrix.submatrix_apply]

end TNLean.PEPS.AreaLaw.Scan

end

end AugmentedReplicaMetricCoordinates

section GlobalReplicaEnergyCoordinates

/-!
## The global replica energy in the scanner coordinates

The replica mean of the physical Hamiltonian, extended by the identities on C
and R, is the same operator in the two descriptions of the augmented sites.
The coordinate identification preserves the physical sites and the ordering
of C and R. The operator identity and the exact complex energy expectation
hold for arbitrary physical matrices and supplied vectors, including zero
replicas and empty configuration spaces.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`06-transport.tex`, lines 335–358, and `07-comparators.tex`,
`comparator:defect-mass`, lines 421–438, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

noncomputable section

open TensorPower TensorPower.ReplicaTransport
open scoped Matrix

namespace TNLean.PEPS.AreaLaw.Scan

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The scanner energy is the original global replica mean under the same
copywise configuration identification. The statement includes zero replicas
and requires no positivity or gap assumption.
Source: OpenAI area-law manuscript, `07-comparators.tex`,
`comparator:defect-mass`, lines 421–438, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem copyMean_augmentOperator_eq_globalReplicaMeanHamiltonian
    (q d k : ℕ) (H : Matrix (V → Fin q) (V → Fin q) ℂ) :
    copyMean (augmentedDimensions (V := V) q (fun _ => d)) k
        (augmentOperator q (fun _ => d) H) =
      (Matrix.globalReplicaMeanHamiltonian (fun _ : V => Fin q) (Fin d) (Fin d) H k).submatrix
        (augmentedReplicaConfigurationEquiv q d k).symm
        (augmentedReplicaConfigurationEquiv q d k).symm := by
  rw [copyMean_augmentOperator_eq_replicaHamiltonian_kronecker]
  ext x y
  simp only [Matrix.globalReplicaMeanHamiltonian, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, augmentedSumReplicaCopiesEquiv,
    Equiv.trans_apply]

/-- The exact complex energy expectation of a supplied scanner vector equals
that of the same vector in the successive physical,C,R coordinates.
No normalization, nonzero-vector or spectral hypothesis is imposed.
Source: OpenAI area-law manuscript, `07-comparators.tex`,
`comparator:defect-mass`, lines 421–438, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem star_dotProduct_copyMean_augmentOperator
    (q d k : ℕ) (H : Matrix (V → Fin q) (V → Fin q) ℂ)
    (w : Config k (fun s => Fin (augmentedDimensions (V := V) q (fun _ => d) s)) → ℂ) :
    star w ⬝ᵥ (copyMean (augmentedDimensions (V := V) q (fun _ => d)) k
        (augmentOperator q (fun _ => d) H) *ᵥ w) =
      star (w ∘ augmentedReplicaConfigurationEquiv q d k) ⬝ᵥ
        (Matrix.globalReplicaMeanHamiltonian (fun _ : V => Fin q) (Fin d) (Fin d) H k *ᵥ
          (w ∘ augmentedReplicaConfigurationEquiv q d k)) := by
  simpa only [copyMean_augmentOperator_eq_globalReplicaMeanHamiltonian] using
    Matrix.star_dotProduct_submatrix_equiv
      (Matrix.globalReplicaMeanHamiltonian (fun _ : V => Fin q) (Fin d) (Fin d) H k)
      (augmentedReplicaConfigurationEquiv q d k) w

end TNLean.PEPS.AreaLaw.Scan

end

end GlobalReplicaEnergyCoordinates
