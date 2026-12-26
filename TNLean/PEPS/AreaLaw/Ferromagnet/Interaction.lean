/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.Transition
public import QICLean.ManyBody.Dynamics.Interaction

/-!
# Pair interactions of ordered spins

Realize arbitrary diagonal on-site potentials, ferromagnetic products of
increasing spin observables, and symmetric nearest-level transitions as
physical interaction terms. This supplies the model and Hermiticity
hypotheses of the area law directly from the coefficients.
-/

@[expose] public section

open scoped Matrix Kronecker
open Matrix Finset

noncomputable section

namespace ManyBody.Ferromagnet

variable {V I : Type} {n : V → ℕ} {m : ℕ}

/-- The nonnegative rate at level `i` joins that level to its successor.
The last level has no successor and its rate is unused. -/
def Transition.adjacent (g : Fin m → ℝ) (hg : ∀ i, 0 ≤ g i) : Transition m where
  rate i j := if i.val + 1 = j.val ∨ j.val + 1 = i.val then g (min i j) else 0
  nonneg i j := by split <;> first | apply hg | exact le_rfl
  diag i := by simp
  band i j h := by
    split at h
    · omega
    · exact (h rfl).elim

theorem Transition.adjacent_hermitian (g : Fin m → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (adjacent g hg).matrix.IsHermitian := by
  ext i j
  simp [adjacent, matrix, min_comm, or_comm]

/-- On a binary site the transition is exactly `g X`. -/
theorem Transition.binary_matrix (g : ℝ) (hg : 0 ≤ g) :
    (adjacent (m := 2) (fun _ ↦ g) (fun _ ↦ hg)).matrix =
      !![(0 : ℂ), (g : ℂ); (g : ℂ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [adjacent, matrix]

/-- Pair couplings indexed by `I`, with possibly site-dependent level counts.
The potential can include arbitrary longitudinal fields and diagonal pieces
of the transverse terms. -/
structure SpinModel (n : V → ℕ) (I : Type) where
  left : I → V
  right : I → V
  coupling : I → ℝ
  ferro : ∀ k, 0 ≤ coupling k
  spin : ∀ i, Fin (n i) →o ℝ
  potential : ∀ i, Fin (n i) → ℝ
  rate : ∀ i, Fin (n i) → ℝ
  nonneg : ∀ i t, 0 ≤ rate i t

namespace SpinModel

/-- Binary levels ordered from spin `-1` to spin `+1`. -/
def isingSpin : Fin 2 →o ℝ where
  toFun k := 2 * (k.val : ℝ) - 1
  monotone' x y h := by
    have hv : x.val ≤ y.val := h
    dsimp only
    gcongr

/-- The transverse Ising model with arbitrary signed longitudinal fields. -/
def ising (s t : I → V) (J : I → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (b g : V → ℝ) (hg : ∀ i, 0 ≤ g i) : SpinModel (fun _ : V ↦ 2) I where
  left := s
  right := t
  coupling := J
  ferro := hJ
  spin _ := isingSpin
  potential i k := -b i * isingSpin k
  rate i _ := g i
  nonneg i _ := hg i

/-- Spin `S = l/2` with `l + 1` levels. In level `k` the longitudinal
spin is `k - l/2`. The squared raising coefficient is `(l - k)(k + 1)`. -/
def spinS (l : V → ℕ) (s t : I → V) (J : I → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (U : ∀ i, Fin (l i + 1) → ℝ) (g : V → ℝ) (hg : ∀ i, 0 ≤ g i) :
    SpinModel (fun i ↦ l i + 1) I where
  left := s
  right := t
  coupling := J
  ferro := hJ
  spin i :=
    { toFun := fun k ↦ (k.val : ℝ) - l i / 2
      monotone' := fun x y h ↦ by
        have hv : x.val ≤ y.val := h
        dsimp only
        gcongr }
  potential := U
  rate i k := g i * Real.sqrt ((l i - (k.val : ℝ)) * (k.val + 1)) / 2
  nonneg i k := div_nonneg (mul_nonneg (hg i) (Real.sqrt_nonneg _)) (by norm_num)

variable [DecidableEq V]

/-- Place one site first in the product. -/
def splitSite (n : V → ℕ) (i : V) :
    Config (fun v ↦ Fin (n v)) ≃o Fin (n i) × (∀ j : {v // v ≠ i}, Fin (n j.val)) where
  toEquiv := Equiv.piSplitAt i (fun v ↦ Fin (n v))
  map_rel_iff' := by
    intro x y
    constructor
    · intro h j
      by_cases hj : j = i
      · subst j
        exact h.1
      · exact h.2 ⟨j, hj⟩
    · intro h
      exact ⟨h i, fun j ↦ h j.val⟩

variable (M : SpinModel n I)

/-- Physical supports, with one index for each site and one for each pair. -/
def support : V ⊕ I → Finset V
  | .inl i => {i}
  | .inr k => {M.left k, M.right k}

theorem support_nonempty (l : V ⊕ I) : (M.support l).Nonempty := by
  cases l <;> simp [support]

variable [Fintype V]

/-- The nonnegative one-site transition, tensored with identity elsewhere. -/
def flip (i : V) :=
  (Transition.adjacent (M.rate i) (M.nonneg i)).onSite (splitSite n i)

theorem flip_supported (i : V) :
    M.flip i ∈ supportedOperators (fun v ↦ Fin (n v)) {i} := by
  let rest := fun x : Config (fun v ↦ Fin (n v)) ↦ fun j : {v // v ≠ i} ↦ x j.val
  have he (σ τ : Config (fun v ↦ Fin (n v))) :
      M.flip i σ τ =
        (Transition.adjacent (M.rate i) (M.nonneg i)).matrix (σ i) (τ i) *
        (if rest σ = rest τ then 1 else 0) := by
    simp only [flip, Transition.onSite, submatrix_apply, kroneckerMap_apply]
    rfl
  refine ⟨?_, ?_⟩
  · rintro σ τ ⟨v, hv, hne⟩
    have hr : rest σ ≠ rest τ := fun h ↦ hne (congrFun h ⟨v, by simpa using hv⟩)
    rw [he, ite_eq_right hr, mul_zero]
  · intro σ τ σ' τ' hσ hτ h h'
    have hr : rest σ = rest τ := funext fun j ↦ h j.val (by simpa using j.property)
    have hr' : rest σ' = rest τ' := funext fun j ↦ h' j.val (by simpa using j.property)
    rw [he, he, ite_eq_left hr, ite_eq_left hr', hσ i (by simp), hτ i (by simp)]

theorem flip_hermitian (i : V) : (M.flip i).IsHermitian := by
  apply IsHermitian.submatrix
  rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one,
    (Transition.adjacent_hermitian _ _).eq]

/-- Minus the energy of one bond. -/
def pair (k : I) (x : Config (fun v ↦ Fin (n v))) : ℝ :=
  M.coupling k * (M.spin (M.left k) (x (M.left k)) * M.spin (M.right k) (x (M.right k)))

/-- The physical Hamiltonian is the sum of on-site terms `U - flip`
and diagonal bond terms `-J f g`. -/
def interaction : Interaction (fun v ↦ Fin (n v)) M.support where
  term := Sum.elim
    (fun i ↦ diagonal (fun x ↦ (M.potential i (x i) : ℂ)) - M.flip i)
    (fun k ↦ -diagonal (fun x ↦ (M.pair k x : ℂ)))
  mem l := by
    cases l with
    | inl i =>
      apply sub_mem _ (M.flip_supported i)
      apply diagonal_mem_supportedOperators
      intro σ τ h
      simp only [h i (by simp)]
    | inr k =>
      apply neg_mem
      apply diagonal_mem_supportedOperators
      intro σ τ h
      simp only [pair, h (M.left k) (by simp [support]), h (M.right k) (by simp [support])]

theorem hermitian (l : V ⊕ I) : (M.interaction.term l).IsHermitian := by
  cases l with
  | inl i =>
    exact (isHermitian_diagonal_of_self_adjoint _ (by ext x; simp)).sub (M.flip_hermitian i)
  | inr k =>
    exact (isHermitian_diagonal_of_self_adjoint _ (by ext x; simp)).neg

omit [DecidableEq V] [Fintype V] in
/-- Every pair term is supermodular in the negative Hamiltonian. -/
theorem pair_supermodular (k : I) (x y : Config (fun v ↦ Fin (n v))) :
    M.pair k x + M.pair k y ≤ M.pair k (x ⊓ y) + M.pair k (x ⊔ y) :=
  ferromagnetic_pair
    ((M.spin (M.left k)).toLatticeHom.comp
      (Pi.evalLatticeHom (α := fun i ↦ Fin (n i)) (M.left k)))
    ((M.spin (M.right k)).toLatticeHom.comp
      (Pi.evalLatticeHom (α := fun i ↦ Fin (n i)) (M.right k)))
    (M.ferro k) x y

variable [Fintype I]

/-- The order hypothesis follows from signs and one-site monotonicity alone. -/
theorem isTransverseFerromagnet : IsTransverseFerromagnet M.interaction.hamiltonian := by
  let d := fun x : Config (fun v ↦ Fin (n v)) ↦
    (∑ k, M.pair k x) - ∑ i, M.potential i (x i)
  have hd (x y) : d x + d y ≤ d (x ⊓ y) + d (x ⊔ y) := by
    unfold d
    rw [sub_add_sub_comm, sub_add_sub_comm, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sub_le_sub
    · exact sum_le_sum fun k _ ↦ M.pair_supermodular k x y
    · exact le_of_eq (sum_congr rfl fun i _ ↦ (unary_field
        (Pi.evalLatticeHom (α := fun v ↦ Fin (n v)) i) (M.potential i) x y).symm)
  refine ⟨d, hd, V, inferInstance, n, fun i ↦ ∀ j : {v // v ≠ i}, Fin (n j.val),
    fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun i ↦ Transition.adjacent (M.rate i) (M.nonneg i), splitSite n, ?_⟩
  rw [LocalInteraction.hamiltonian, Fintype.sum_sum_type]
  ext x y
  by_cases h : x = y
  · subst y
    simp [interaction, Matrix.sum_apply, d, sum_sub_distrib, flip]
    ring
  · simp [interaction, Matrix.sum_apply, h, flip]

end SpinModel

end ManyBody.Ferromagnet
