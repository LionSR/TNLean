/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.Basic
public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.FusionRing

/-!
# Dimension bounds from a cut in a fusion chain

For a nonnegative integer representation with dual labels acting by transposes,
the regular element acts by a symmetric nonnegative matrix `R`. Its square is
the global dimension times `R`. Consequently any diagonal entry is at most the
global dimension, while their sum is at least the global dimension.

The two bounds apply to different representations. A single simple boundary
condition gives the diagonal bound. Decomposing a state across a cut gives a
sum over pairs of sectors, hence the trace bound. This file proves the finite
multiplicity statements. It does not assume a particular tensor normal form.
-/

@[expose] public section

noncomputable section

namespace MPOTensor

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of the squared Frobenius–Perron dimensions of the simple labels. -/
def fusionDimension (N : ι → ι → ι → ℕ) : ℝ :=
  ∑ a, perronFrobeniusDim N a ^ 2

/-- The regular element acts on the sector labels by this matrix. The first
index is the input label, as in `IsNIMRep`. -/
def regularAction (N : ι → ι → ι → ℕ) (M : ι → κ → κ → ℕ) (i j : κ) : ℝ :=
  ∑ a, perronFrobeniusDim N a * (M a i j : ℝ)

variable {N : ι → ι → ι → ℕ} {M : ι → κ → κ → ℕ} {e : ι} {dual : ι → ι}

namespace IsFusionRing

theorem fusionDimension_pos (hN : IsFusionRing N e dual) : 0 < fusionDimension N :=
  Finset.sum_pos (fun a _ ↦ pow_pos (hN.perronFrobeniusDim_pos a) 2) ⟨e, Finset.mem_univ e⟩

theorem regularAction_nonneg (hN : IsFusionRing N e dual) (M : ι → κ → κ → ℕ)
    (i j : κ) : 0 ≤ regularAction N M i j :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (hN.perronFrobeniusDim_pos a).le (Nat.cast_nonneg _)

theorem regularAction_diag_pos (hN : IsFusionRing N e dual) (hu : ∀ i, M e i i = 1)
    (i : κ) : 0 < regularAction N M i i := by
  refine Finset.sum_pos' (fun a _ ↦
    mul_nonneg (hN.perronFrobeniusDim_pos a).le (Nat.cast_nonneg _)) ⟨e, Finset.mem_univ e, ?_⟩
  simp [hu, hN.perronFrobeniusDim_unit]

theorem regularAction_symm (hN : IsFusionRing N e dual) (ht : IsTransposeDual M dual)
    (i j : κ) : regularAction N M i j = regularAction N M j i := by
  refine Finset.sum_equiv (Function.Involutive.toPerm dual hN.dual_dual)
    (fun _ ↦ by simp) (fun a _ ↦ ?_)
  change _ = perronFrobeniusDim N (dual a) * (M (dual a) j i : ℝ)
  rw [hN.perronFrobeniusDim_dual, ht]

/-- The dimension vector is a left eigenvector of every fusion matrix. -/
theorem sum_dim_mul (hN : IsFusionRing N e dual) (a c : ι) :
    ∑ b, perronFrobeniusDim N b * (N a b c : ℝ) =
      perronFrobeniusDim N a * perronFrobeniusDim N c := by
  have h := hN.isFusionCharacter_perronFrobeniusDim.2 (dual a) c
  rw [hN.perronFrobeniusDim_dual] at h
  rw [h]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [hN.frobenius_left a b c, mul_comm]

variable [Fintype κ]

/-- Fusing any simple label into the regular element multiplies it by its dimension. -/
theorem regularAction_mul (hN : IsFusionRing N e dual) (hM : IsNIMRep N M)
    (a : ι) (i j : κ) :
    ∑ k, regularAction N M i k * (M a k j : ℝ) =
      perronFrobeniusDim N a * regularAction N M i j := by
  let d := perronFrobeniusDim N
  have h (b : ι) : ∑ k, (M b i k : ℝ) * M a k j = ∑ c, (N a b c : ℝ) * M c i j := by
    exact_mod_cast (hM a b i j).symm
  calc
    _ = ∑ b, d b * ∑ k, (M b i k : ℝ) * M a k j := by
      simp only [regularAction, d, Finset.sum_mul, mul_assoc, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ c, (∑ b, d b * (N a b c : ℝ)) * M c i j := by
      simp_rw [h, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by
      simp only [d, hN.sum_dim_mul, regularAction, Finset.mul_sum, mul_assoc]

/-- The dimension-weighted rows form a Gram matrix proportional to the action itself. -/
theorem regularAction_dot (hN : IsFusionRing N e dual) (hM : IsNIMRep N M)
    (ht : IsTransposeDual M dual) (i j : κ) :
    ∑ k, regularAction N M i k * regularAction N M j k =
      fusionDimension N * regularAction N M i j := by
  let R := regularAction N M
  let d := perronFrobeniusDim N
  calc
    _ = ∑ k, R i k * R k j := by
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hN.regularAction_symm ht j k]
    _ = ∑ a, d a * ∑ k, R i k * M a k j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (f := fun a k ↦ d a * (R i k * M a k j))]
      exact Finset.sum_congr rfl fun k _ ↦ by
        change R i k * (∑ a, d a * M a k j) = _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = _ := by
      simp only [d, R, hN.regularAction_mul hM, fusionDimension, Finset.sum_mul, sq, mul_assoc]

private theorem regularAction_sq_sum (hN : IsFusionRing N e dual) (hM : IsNIMRep N M)
    (ht : IsTransposeDual M dual) (i : κ) :
    ∑ j, regularAction N M i j ^ 2 = fusionDimension N * regularAction N M i i := by
  simpa only [sq] using hN.regularAction_dot hM ht i i

private theorem regularAction_sq_le (hN : IsFusionRing N e dual) (hM : IsNIMRep N M)
    (ht : IsTransposeDual M dual) (i j : κ) :
    regularAction N M i j ^ 2 ≤ regularAction N M i i * regularAction N M j j := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (regularAction N M i) (regularAction N M j)
  rw [hN.regularAction_dot hM ht, hN.regularAction_sq_sum hM ht,
    hN.regularAction_sq_sum hM ht, mul_pow, mul_mul_mul_comm, ← sq] at h
  exact (mul_le_mul_iff_right₀ (pow_pos hN.fusionDimension_pos 2)).mp h

/-- The regular action has trace at least the global dimension. The unit condition
is needed only on the diagonal. -/
theorem fusionDimension_le_trace (hN : IsFusionRing N e dual) (hM : IsNIMRep N M)
    (ht : IsTransposeDual M dual) (hu : ∀ i, M e i i = 1) [Nonempty κ] :
    fusionDimension N ≤ ∑ i, regularAction N M i i := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  apply (mul_le_mul_iff_left₀ (hN.regularAction_diag_pos hu i)).mp
  rw [← hN.regularAction_sq_sum hM ht, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ (hN.regularAction_sq_le hM ht i j).trans_eq (mul_comm _ _)

/-- The dimension of a simple object's internal end is at most the global dimension. -/
theorem regularAction_diag_le (hN : IsFusionRing N e dual) (hM : IsNIMRep N M)
    (ht : IsTransposeDual M dual) (hu : ∀ i, M e i i = 1) (i : κ) :
    regularAction N M i i ≤ fusionDimension N := by
  apply (mul_le_mul_iff_left₀ (hN.regularAction_diag_pos hu i)).mp
  rw [← hN.regularAction_sq_sum hM ht, ← sq]
  exact Finset.single_le_sum (f := fun j ↦ regularAction N M i j ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Saturation isolates the chosen sector. Every simple label acts there by
its Frobenius–Perron dimension, which must therefore be an integer. -/
theorem sector_of_regularAction_diag_eq (hN : IsFusionRing N e dual) (hM : IsNIMRep N M)
    (ht : IsTransposeDual M dual) (i : κ) (he : regularAction N M i i = fusionDimension N) :
    ∀ a, (M a i i : ℝ) = perronFrobeniusDim N a ∧ ∀ j, j ≠ i → M a i j = 0 := by
  have hz (j : κ) (hj : j ≠ i) : regularAction N M i j = 0 := by
    have h := Finset.add_le_sum (f := fun k ↦ regularAction N M i k ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j) (Finset.mem_univ i) hj
    rw [hN.regularAction_sq_sum hM ht, he, sq (fusionDimension N)] at h
    have hle := (add_le_iff_nonpos_left).mp h
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  intro a
  constructor
  · have h := hN.regularAction_mul hM a i i
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj ↦ by rw [hz j hj, zero_mul]), he, mul_comm (perronFrobeniusDim N a)] at h
    exact mul_left_cancel₀ hN.fusionDimension_pos.ne' h
  · intro j hj
    have h := Finset.single_le_sum (f := fun b ↦ perronFrobeniusDim N b * (M b i j : ℝ))
      (fun b _ ↦ mul_nonneg (hN.perronFrobeniusDim_pos b).le (Nat.cast_nonneg _))
      (Finset.mem_univ a)
    have hzero := h.trans_eq (hz j hj)
    by_contra hne
    exact (not_lt.mpr hzero) (mul_pos (hN.perronFrobeniusDim_pos a)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)))

end IsFusionRing

variable [Fintype κ] [Fintype τ]

/-- If a representation restricts across a cut with multiplicities `P i j`,
this counts intertwiners back into it after fusing `a` on the first side. -/
def cutMultiplicity (M : ι → κ → κ → ℕ) (P : κ → τ → ℕ) (a : ι) : ℕ :=
  ∑ i, ∑ k, M a i k * ∑ j, P i j * P k j

/-- The dimension obtained by weighting each cut multiplicity by the dimension
of its charge. -/
def cutDimension (N : ι → ι → ι → ℕ) (M : ι → κ → κ → ℕ) (P : κ → τ → ℕ) : ℝ :=
  ∑ a, perronFrobeniusDim N a * (cutMultiplicity M P a : ℝ)

/-- The branching formula expresses the same dimension using the simple
bulk sectors `z`. Here `b z a` counts the copies of `a` in the restriction of `z`. -/
theorem cutDimension_eq_of_branching {ζ : Type*} [Fintype ζ] (N : ι → ι → ι → ℕ)
    (M : ι → κ → κ → ℕ) (P : κ → τ → ℕ) (b : ζ → ι → ℕ) (h : ζ → ℕ)
    (hb : ∀ a, cutMultiplicity M P a = ∑ z, b z a * h z) :
    cutDimension N M P =
      ∑ z, (∑ a, perronFrobeniusDim N a * (b z a : ℝ)) * h z := by
  simp only [cutDimension, hb, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

/-- The weighted dimension is the contraction of the regular action with
the Gram matrix of the multiplicity rows. -/
theorem cutDimension_eq_sum (N : ι → ι → ι → ℕ) (M : ι → κ → κ → ℕ) (P : κ → τ → ℕ) :
    cutDimension N M P =
      ∑ i, ∑ k, regularAction N M i k * ((∑ j, P i j * P k j : ℕ) : ℝ) := by
  let G (i k : κ) := ∑ j, P i j * P k j
  change (∑ a, perronFrobeniusDim N a * ((∑ i, ∑ k, M a i k * G i k : ℕ) : ℝ)) =
    ∑ i, ∑ k, regularAction N M i k * (G i k : ℝ)
  simp only [Nat.cast_sum, Nat.cast_mul, regularAction, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

namespace IsFusionRing

variable {P : κ → τ → ℕ}

omit [Fintype κ] in
private theorem diag_le_cut (hN : IsFusionRing N e dual) (M : ι → κ → κ → ℕ)
    (hp : ∀ i, ∃ j, P i j ≠ 0) [DecidableEq κ] (i k : κ) :
    (if k = i then regularAction N M i k else 0) ≤
      regularAction N M i k * ((∑ j, P i j * P k j : ℕ) : ℝ) := by
  split
  · subst k
    obtain ⟨j, hj⟩ := hp i
    have hpos : 0 < ∑ t, P i t * P i t :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨j, Finset.mem_univ _, Nat.mul_pos (Nat.pos_of_ne_zero hj) (Nat.pos_of_ne_zero hj)⟩
    exact le_mul_of_one_le_right (hN.regularAction_nonneg M i i)
      (by exact_mod_cast Nat.succ_le_of_lt hpos)
  · exact mul_nonneg (hN.regularAction_nonneg M i k) (Nat.cast_nonneg _)

theorem trace_le_cutDimension (hN : IsFusionRing N e dual) (M : ι → κ → κ → ℕ)
    (hp : ∀ i, ∃ j, P i j ≠ 0) :
    ∑ i, regularAction N M i i ≤ cutDimension N M P := by
  classical
  rw [cutDimension_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
    Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hN.diag_le_cut M hp i k

/-- A nonempty decomposition into pairs of independent sectors forces a lower
bound on the total dimension. Unused row labels must be removed first. -/
theorem fusionDimension_le_cutDimension [Nonempty κ] (hN : IsFusionRing N e dual)
    (hM : IsNIMRep N M) (ht : IsTransposeDual M dual) (hu : ∀ i, M e i i = 1)
    (hp : ∀ i, ∃ j, P i j ≠ 0) :
    fusionDimension N ≤ cutDimension N M P :=
  (hN.fusionDimension_le_trace hM ht hu).trans (hN.trace_le_cutDimension M hp)

private theorem regularAction_pos_of_trace_eq (hN : IsFusionRing N e dual)
    (hM : IsNIMRep N M) (ht : IsTransposeDual M dual) (hu : ∀ i, M e i i = 1)
    (he : ∑ i, regularAction N M i i = fusionDimension N) (i j : κ) :
    0 < regularAction N M i j := by
  have hsum : ∑ k, regularAction N M i k ^ 2 =
      ∑ k, regularAction N M i i * regularAction N M k k := by
    rw [hN.regularAction_sq_sum hM ht, ← Finset.mul_sum, he, mul_comm]
  have heq := (Finset.sum_eq_sum_iff_of_le
    (fun k _ ↦ hN.regularAction_sq_le hM ht i k)).mp hsum j (Finset.mem_univ _)
  refine (hN.regularAction_nonneg M i j).lt_of_ne ?_
  intro hz
  rw [← hz, zero_pow (by decide)] at heq
  exact (mul_pos (hN.regularAction_diag_pos hu i) (hN.regularAction_diag_pos hu j)).ne heq

private theorem gram_of_trace_eq_cut (hN : IsFusionRing N e dual)
    (hp : ∀ i, ∃ j, P i j ≠ 0) (hr : ∀ i k, 0 < regularAction N M i k)
    (he : ∑ i, regularAction N M i i = cutDimension N M P) [DecidableEq κ] (i k : κ) :
    ∑ j, P i j * P k j = if k = i then 1 else 0 := by
  let f (s t : κ) := if t = s then regularAction N M s t else 0
  let g (s t : κ) := regularAction N M s t * ((∑ j, P s j * P t j : ℕ) : ℝ)
  have le (s t : κ) : f s t ≤ g s t := hN.diag_le_cut M hp s t
  have total : ∑ s, ∑ t, f s t = ∑ s, ∑ t, g s t := by
    simp only [f, g, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [he, cutDimension_eq_sum]
  have row := (Finset.sum_eq_sum_iff_of_le
    (fun s _ ↦ Finset.sum_le_sum (fun t _ ↦ le s t))).mp total i (Finset.mem_univ _)
  have h := (Finset.sum_eq_sum_iff_of_le (fun t _ ↦ le i t)).mp row k (Finset.mem_univ _)
  have he' : (↑(∑ j, P i j * P k j : ℕ) : ℝ) = if k = i then 1 else 0 := by
    apply mul_left_cancel₀ (hr i k).ne'
    simpa only [f, g, mul_ite, mul_one, mul_zero] using h.symm
  exact_mod_cast he'

/-- At equality there is a perfect matching of the two sets of sector labels.
This direction uses only the fusion action on the first set of labels. -/
theorem pairing_of_cutDimension_le [Nonempty κ] (hN : IsFusionRing N e dual)
    (hM : IsNIMRep N M) (ht : IsTransposeDual M dual) (hu : ∀ i, M e i i = 1)
    (hp : ∀ i, ∃ j, P i j ≠ 0) (hq : ∀ j, ∃ i, P i j ≠ 0)
    (he : cutDimension N M P ≤ fusionDimension N) :
    ∃ σ : κ ≃ τ, ∀ i, P i (σ i) = 1 ∧ ∀ j, j ≠ σ i → P i j = 0 := by
  classical
  have h₁ := hN.fusionDimension_le_trace hM ht hu
  have h₂ := hN.trace_le_cutDimension M hp
  have hr := hN.regularAction_pos_of_trace_eq hM ht hu (le_antisymm (h₂.trans he) h₁)
  have gram := hN.gram_of_trace_eq_cut hp hr (le_antisymm h₂ (he.trans h₁))
  choose σ hσ hz using fun i ↦ exists_eq_one_of_sum_mul_self_eq_one
    (f := P i) (by simpa using gram i i)
  have inj : Function.Injective σ := by
    intro i k hik
    by_contra hne
    have h := Finset.single_le_sum (f := fun j ↦ P i j * P k j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (σ i))
    rw [gram, ite_eq_right (Ne.symm hne), hσ, hik, hσ] at h
    exact Nat.not_succ_le_zero 0 h
  have surj : Function.Surjective σ := by
    intro j
    obtain ⟨i, hi⟩ := hq j
    exact ⟨i, by_contradiction fun h ↦ hi (hz i j (Ne.symm h))⟩
  exact ⟨Equiv.ofBijective σ ⟨inj, surj⟩, fun i ↦ ⟨hσ i, hz i⟩⟩

/-- Compare the cut with a connected boundary condition for a possibly different
fusion ring of the same global dimension. If they describe the same internal
dimension, the cut pairs sectors bijectively and the boundary sector generates a
one-object action. This is an obstruction at the level of multiplicities.
A tensor functor also has to respect the associator. -/
theorem cut_of_connected_boundary [Nonempty κ] {ι' κ' : Type*}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ']
    {S : ι' → ι' → ι' → ℕ} {e' : ι'} {dual' : ι' → ι'} {T : ι' → κ' → κ' → ℕ}
    (hN : IsFusionRing N e dual) (hM : IsNIMRep N M) (ht : IsTransposeDual M dual)
    (hu : ∀ i, M e i i = 1) (hp : ∀ i, ∃ j, P i j ≠ 0) (hq : ∀ j, ∃ i, P i j ≠ 0)
    (hS : IsFusionRing S e' dual') (hT : IsNIMRep S T) (ht' : IsTransposeDual T dual')
    (hu' : ∀ i, T e' i i = 1) (p : κ')
    (hd : fusionDimension N = fusionDimension S)
    (hc : cutDimension N M P = regularAction S T p p) :
    cutDimension N M P = fusionDimension N ∧
      (∃ σ : κ ≃ τ, ∀ i, P i (σ i) = 1 ∧ ∀ j, j ≠ σ i → P i j = 0) ∧
      ∀ a, (T a p p : ℝ) = perronFrobeniusDim S a ∧ ∀ j, j ≠ p → T a p j = 0 := by
  have hi : cutDimension N M P ≤ fusionDimension N := by
    rw [hd, hc]
    exact hS.regularAction_diag_le hT ht' hu' p
  have eq := le_antisymm hi (hN.fusionDimension_le_cutDimension hM ht hu hp)
  exact ⟨eq, hN.pairing_of_cutDimension_le hM ht hu hp hq hi,
    hS.sector_of_regularAction_diag_eq hT ht' p (hc.symm.trans (eq.trans hd))⟩

end IsFusionRing

end MPOTensor
