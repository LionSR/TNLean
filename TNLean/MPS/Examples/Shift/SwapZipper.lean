/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.Intervention
public import TNLean.MPS.Examples.Shift.Shift
import TNLean.MPS.Tensor.Words.CyclicTrace

/-!
# A register swap whose square has a free bare zipper overlap

The involution swaps the second register with the first register of the next site.
Its local matrices run through the matrix units, yet the stack with itself has a
common zero row and column. The identity channel therefore admits any bare overlap.
-/

@[expose] public section

noncomputable section

open MPTensor MPSTensor Matrix
open scoped Matrix ComplexOrder Kronecker

namespace MPOTensor.RegisterSwap

variable {m L : ℕ} (f g : Fin m × Fin m ≃ Fin (m * m))

/-- A nearest-neighbour register exchange. We allow separate numberings of the
physical and virtual pairs so reflection and adjunction just change the numbering. -/
def tensor : MPOTensor (m * m) (m * m) := fun p =>
  single (g ((f.symm p.1).1, (f.symm p.2).1)) (g ((f.symm p.2).2, (f.symm p.1).2)) 1

theorem injective : Kraus.IsInjective (tensor f g) := by
  rw [Kraus.isInjective_iff_injective_traceMap]
  intro X Y h
  ext i j
  obtain ⟨⟨a, b⟩, rfl⟩ := g.surjective i
  obtain ⟨⟨c, e⟩, rfl⟩ := g.surjective j
  simpa [tensor, trace, Matrix.mul_apply, single_apply, ite_and] using
    congrFun h (f (c, b), f (e, a))

private theorem adjoint :
    physicalAdjointTensor (tensor f g) = tensor f ((Equiv.prodComm _ _).trans g) := by
  funext p
  ext a b
  simp [tensor, physicalAdjointTensor, single_apply]

private theorem dagger :
    daggerTensor (tensor f g) = tensor ((Equiv.prodComm _ _).trans f) g := by
  funext p
  ext a b
  simp [daggerTensor, bondTranspose, adjoint, tensor, single_apply, and_comm]

private theorem gram_one (i j k l : Fin m) :
    gramEnd (tensor f g) (f (i, k), f (j, l)) 1 =
      if k = l then (m : ℂ) • ∑ u, single (g (i, u)) (g (j, u)) 1 else 0 := by
  rw [gramEnd_apply, ← f.sum_comp, Fintype.sum_prod_type]
  by_cases h : k = l <;>
    simp [tensor, conjTranspose_single, h, Finset.smul_sum, Matrix.smul_single]

private theorem gram_entry (a b c e i j : Fin m) :
    (∑ v, gramEnd (tensor f g) (f (a, b), f (c, e)) 1 (g (v, i)) (g (v, j))) =
      if f (a, b) = f (c, e) then ∑ v, (1 : Matrix (Fin (m * m)) (Fin (m * m)) ℂ)
        (g (v, i)) (g (v, j)) else 0 := by
  rw [Fintype.sum_eq_single a]
  · by_cases h : i = j <;> by_cases he : b = e <;> by_cases ha : a = c <;>
      simp [gram_one, Matrix.sum_apply, single_apply, Matrix.one_apply, he, ha, h, ite_and]
    grind
  · intro x hx
    by_cases he : b = e <;>
      simp [gram_one, Matrix.sum_apply, he, Ne.symm hx]

private theorem gram (X : Matrix (Fin (m * m)) (Fin (m * m)) ℂ) (p : Fin (m * m) × Fin (m * m)) :
    gramEnd (tensor f g) p X = ∑ u, single (g ((f.symm p.1).1, u)) (g ((f.symm p.2).1, u))
      (∑ v, X (g (v, (f.symm p.1).2)) (g (v, (f.symm p.2).2))) := by
  rw [gramEnd_apply, ← f.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  simp only [tensor, Equiv.symm_apply_apply, conjTranspose_single, star_one,
    single_mul_mul_single, one_mul, mul_one]
  exact (map_sum (singleAddMonoidHom (g ((f.symm p.1).1, u)) (g ((f.symm p.2).1, u)))
    (fun v => X (g (v, (f.symm p.1).2)) (g (v, (f.symm p.2).2))) Finset.univ).symm

private theorem test (p q : Fin (m * m) × Fin (m * m)) :
    gramEnd (tensor f g) p (gramEnd (tensor f g) q 1) =
      if q.1 = q.2 then gramEnd (tensor f g) p 1 else 0 := by
  obtain ⟨x, y⟩ := q
  obtain ⟨⟨a, b⟩, rfl⟩ := f.surjective x
  obtain ⟨⟨c, e⟩, rfl⟩ := f.surjective y
  rw [gram f g _ p, gram f g 1 p]
  simp only [gram_entry]
  split <;> simp

private theorem fixed :
    ∑ p, tensor f g p * 1 * (tensor f g p)ᴴ = ((m * m : ℕ) : ℂ) • 1 := by
  rw [← sum_gramEnd, ← f.sum_comp, Fintype.sum_prod_type]
  simp only [gram_one, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.smul_sum, smul_smul, Nat.cast_mul]
  have h : ∑ i, ∑ u, (single (g (i, u)) (g (i, u)) 1 :
      Matrix (Fin (m * m)) (Fin (m * m)) ℂ) = 1 := by
    rw [← Fintype.sum_prod_type', g.sum_comp (fun a => single a a (1 : ℂ)), sum_single_one]
  rw [h]

theorem topological [NeZero m] : HasTopologicalEnds (tensor f g) 1 1 := by
  have h : conjMat (1 : Matrix (Fin (m * m)) (Fin (m * m)) ℂ) = 1 := by
    ext
    simp [conjMat, Matrix.one_apply]
  refine ⟨.one, .one, test f g, ?_, ?_, ?_, (↑(m * m : ℕ) : ℂ), ?_, fixed f g, ?_⟩
  · rw [dagger]; exact test _ _
  · rw [h, adjoint]; exact test _ _
  · rw [h, adjoint, dagger]; exact test _ _
  · exact_mod_cast NeZero.ne (m * m)
  · rw [← sum_daggerTensor_mul_mul, dagger]; exact fixed _ _

private def partner [NeZero L] (σ : Fin L → Fin (m * m)) : Fin L → Fin (m * m) :=
  fun v => f ((f.symm (σ (v - 1))).2, (f.symm (σ (v + 1))).1)

private theorem partner_twice [NeZero L] (σ : Fin L → Fin (m * m)) :
    partner f (partner f σ) = σ := by
  funext v
  simp [partner]

private theorem entry [NeZero L] (σ τ : Fin L → Fin (m * m)) :
    mpo (tensor f g) L σ τ = if partner f σ = τ then 1 else 0 := by
  rw [mpo_apply_eq_trace_kraus_evalWord, trace_evalWord_eq_sum_cyclic,
    Fintype.sum_eq_single (fun v => g ((f.symm (σ v)).1, (f.symm (τ v)).1)) fun b hb => ?_]
  · split_ifs with h
    · subst τ
      exact Finset.prod_eq_one fun v _ => by simp [partner, tensor]
    · have hn : ¬ ∀ v, (f.symm (τ v)).2 = (f.symm (σ (v + 1))).1 ∧
          (f.symm (σ v)).2 = (f.symm (τ (v + 1))).1 := by
        intro he
        apply h
        funext v
        apply f.symm.injective
        apply Prod.ext
        · simpa [partner] using (he (v - 1)).2
        · simpa [partner] using (he v).1.symm
      obtain ⟨v, hv⟩ := not_forall.mp hn
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [tensor, hv])
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hb
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [tensor, Ne.symm hv])

/-- On each nonempty ring, the second swap undoes the first. -/
theorem involution (hL : 0 < L) : mpo (tensor f g) L * mpo (tensor f g) L = 1 := by
  have : NeZero L := ⟨hL.ne'⟩
  ext σ τ
  simp only [Matrix.mul_apply, entry, Matrix.one_apply]
  rw [Fintype.sum_eq_single (partner f σ) fun x hx => ?_]
  · simp [partner_twice]
  · simp [Ne.symm hx]

private theorem injective_id [NeZero m] : Kraus.IsInjective (idTensor m) := by
  rw [Kraus.isInjective_iff_injective_traceMap]
  intro X Y h
  ext i j
  simpa [idTensor, trace, Subsingleton.elim i 0, Subsingleton.elim j 0] using
    congrFun h (0, 0)

private def point (a b : Fin m) :=
  finProdFinEquiv (g (a, a), g (b, b))

private theorem null_row {a b : Fin m} (h : a ≠ b)
    (p : Fin (m * m) × Fin (m * m)) (v : Fin (m * m * (m * m))) :
    mulTensor (tensor f g) (tensor f g) p (point g a b) v = 0 := by
  obtain ⟨i, j⟩ := p
  simp only [mulTensor_apply, submatrix_apply, Matrix.sum_apply, kroneckerMap_apply,
    point, Equiv.symm_apply_apply, tensor, single_apply, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  apply Finset.sum_eq_zero
  intro u _
  split_ifs <;> grind

private theorem null_column {a b : Fin m} (h : a ≠ b)
    (p : Fin (m * m) × Fin (m * m)) (v : Fin (m * m * (m * m))) :
    mulTensor (tensor f g) (tensor f g) p v (point g a b) = 0 := by
  obtain ⟨i, j⟩ := p
  simp only [mulTensor_apply, submatrix_apply, Matrix.sum_apply, kroneckerMap_apply,
    point, Equiv.symm_apply_apply, tensor, single_apply, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  apply Finset.sum_eq_zero
  intro u _
  split_ifs <;> grind

/-- The common zero row and column survive any blocking. -/
theorem defect {a b : Fin m} (h : a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ cutDefect (mulTensor (tensor f g) (tensor f g)) k := by
  let M := single (0 : Fin 1) (point g a b) (1 : ℂ)
  let N := single (point g a b) (0 : Fin 1) (1 : ℂ)
  suffices (1 : Matrix (Fin 1) (Fin 1) ℂ).rank ≤
      cutDefect (mulTensor (tensor f g) (tensor f g)) k by simpa using this
  rw [← cutDefect_factorization]
  refine ⟨M, N, ?_, ?_, ?_⟩
  · rintro (_ | ⟨p, w⟩) hw
    · simp at hw
      lia
    rw [Kraus.evalWord_cons, ← Matrix.mul_assoc]
    have hM : M * mulTensor (tensor f g) (tensor f g) p = 0 := by
      ext i j
      rw [Subsingleton.elim i 0]
      simp [M, null_row f g h]
    rw [hM, Matrix.zero_mul]
  · intro w hw
    induction w using List.reverseRecOn with
    | nil => simp at hw; lia
    | append_singleton v p _ =>
      rw [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
        Matrix.mul_assoc]
      have hN : mulTensor (tensor f g) (tensor f g) p * N = 0 := by
        ext i j
        rw [Subsingleton.elim j 0]
        simp [N, null_column f g h]
      rw [hN, Matrix.mul_zero]
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [M, N]

open ZipperPair

/-- The two copies of an injective, topological involution fuse to the identity.
Two complete choices with the same supported maps and forms can have any bare
comparison, including zero. Their word comparison is always the identity. -/
theorem arbitrary_overlap [NeZero m] {a b : Fin m} (h : a ≠ b) :
    ∃ P : Unit → ZipperPair (mulTensor (tensor f g) (tensor f g)) (idTensor (m * m))
        (productBoundary 1 1) (productBoundary 1 1) 1,
      Complete P ∧ ∀ z : ℂ, ∃ P' Q', Relift P P' ∧ Relift P Q' ∧
        (P' ()).L * (Q' ()).R = z • 1 ∧ (P' ()).overlap (Q' ()) = 1 := by
  obtain ⟨F, _, hc⟩ := exists_zippers_of_periodic_fusion
    (topological f g) (topological f g) (Finset.univ : Finset Unit)
    (dim := fun _ => 1) (fun _ => idTensor (m * m)) (fun _ _ => injective_id)
    (fun _ _ => Nat.zero_lt_one) (fun n hn => by simp [involution f g hn, mpo_idTensor])
  let u : (Finset.univ : Finset Unit) := ⟨(), Finset.mem_univ _⟩
  let P := fun _ : Unit => F u
  have hP : Complete P := by
    intro v w hv hw
    have e := hc v w hv hw
    rw [Fintype.sum_eq_single u (fun i hi => (hi (Subsingleton.elim _ _)).elim)] at e
    simpa only [Fintype.sum_unique] using e
  refine ⟨P, hP, fun z => ?_⟩
  let E : Matrix (Σ _ : Unit, Fin 1) (Σ _ : Unit, Fin 1) ℂ := z • 1 - 1
  have hr : E.rank ≤ 1 := by simpa using Matrix.rank_le_card_width E
  obtain ⟨P', Q', h₁, h₂, he⟩ := (exists_relift_iff_rank_le hP hP E).mpr
    (hr.trans (defect f g h le_rfl))
  refine ⟨P', Q', h₁, h₂, ?_, ((h₁.agree ()).overlap_eq (h₂.agree ())).trans (overlap_self _)⟩
  rw [comparison_self P hP, show 1 + E = z • 1 by unfold E; abel] at he
  ext i j
  simpa [bareComparison, Matrix.one_apply] using
    congrArg (fun M => M ⟨(), i⟩ ⟨(), j⟩) he

/-- Control experiment. A shift and its inverse have the same closed product
and the same bond dimensions as the swap pair, with zero cut defect. -/
theorem shift_defect (d : ℕ) [NeZero d] :
    cutDefect (mulTensor (rightShiftTensor d) (leftShiftTensor d)) 1 = 0 := by
  rw [cutDefect_eq_zero_iff]
  refine le_trans le_top ?_
  rw [← (Pi.basisFun ℂ (Fin (d * d))).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, rfl⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  unfold wordImages
  refine Submodule.mem_iSup_of_mem [(i, j)] (Submodule.mem_iSup_of_mem rfl ?_)
  refine ⟨Pi.single (finProdFinEquiv (0, 0)) 1, ?_⟩
  simp only [Matrix.mulVecLin_apply, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
    mulVec_single_one, Pi.basisFun_apply]
  funext x
  obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective x
  by_cases h : i = u <;>
    simp [col, mulTensor, submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      rightShiftTensor, leftShiftTensor, physicalAdjointTensor, single_apply, Pi.single_apply,
      ite_and, eq_comm, h]

/-- The unmarked products agree on every nonempty ring. -/
theorem same_product (hL : 0 < L) :
    mpo (tensor f g) L * mpo (tensor f g) L =
      mpo (rightShiftTensor (m * m)) L * mpo (leftShiftTensor (m * m)) L := by
  have : NeZero L := ⟨hL.ne'⟩
  rw [involution f g hL, mpo_rightShiftTensor, mpo_leftShiftTensor]
  exact (Unitary.mem_iff.1
    (Equiv.Perm.permMatrix_mem_unitaryGroup (rotateConfig L (m * m)))).2.symm

private theorem diagonal_probe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℂ) (h : U * V = 1) (x y : ι) (hy : ∀ z, z ≠ y → U x z = 0)
    (o : ι → ℂ) : (U * diagonal o * V) x x = o y := by
  have he : (U * V) x x = 1 := by rw [h, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Fintype.sum_eq_single y fun z hz => by rw [hy z hz, zero_mul]] at he
  rw [Matrix.mul_apply, Fintype.sum_eq_single y fun z hz => by
    rw [mul_diagonal, hy z hz, zero_mul, zero_mul]]
  rw [mul_diagonal, mul_right_comm, he, one_mul]

/-- One real diagonal operation distinguishes the two circuits. For two
qubits per site and `a = 0`, this is Pauli Z on the first qubit of site zero.
The input and output configurations are both `(aa, ba, aa)`. -/
theorem one_site_probe {a b : Fin m} (h : a ≠ b) :
    let x : Fin 3 → Fin (m * m) := fun i => f (if i = 1 then b else a, a)
    let Z := diagonal fun z : Fin 3 → Fin (m * m) =>
      if (f.symm (z 0)).1 = a then (1 : ℂ) else -1
    (mpo (tensor f g) 3 * Z * mpo (tensor f g) 3) x x = 1 ∧
    (mpo (rightShiftTensor (m * m)) 3 * Z * mpo (leftShiftTensor (m * m)) 3) x x = -1 := by
  intro x Z
  have hu := involution f g (L := 3) (by decide)
  have hv := (same_product f g (L := 3) (by decide)).symm.trans hu
  constructor
  · unfold Z
    rw [diagonal_probe _ _ hu x (partner f x) (fun z hz => by rw [entry, ite_eq_right hz.symm])]
    simp [partner, x]
  · unfold Z
    rw [diagonal_probe _ _ hv x (rotateConfig 3 (m * m) x) ?_]
    · simp [rotateConfig_apply, x, Ne.symm h]
    · intro z hz
      rw [mpo_rightShiftTensor_apply]
      simpa [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] using Ne.symm hz

/-- The probe inequalities distinguish the two closed identity products. -/
theorem detectable [NeZero m] {a b : Fin m} (h : a ≠ b) :
    HasProbeRank (interventionTable (tensor f g) (tensor f g)) 1 1 ∧
      ¬ HasProbeRank (interventionTable (rightShiftTensor (m * m))
        (leftShiftTensor (m * m))) 1 1 := by
  have hr (d : ℕ) : Kraus.IsInjective (rightShiftTensor d) := by
    rw [Kraus.isInjective_iff_injective_traceMap]
    intro X Y h
    ext i j
    simpa [rightShiftTensor, trace, Matrix.mul_apply, single_apply, ite_and] using
      congrFun h (j, i)
  have hl (d : ℕ) : Kraus.IsInjective (leftShiftTensor d) := by
    rw [Kraus.isInjective_iff_injective_traceMap]
    intro X Y h
    ext i j
    simpa [leftShiftTensor, physicalAdjointTensor, rightShiftTensor, trace,
      Matrix.mul_apply, single_apply, ite_and] using congrFun h (i, j)
  rw [hasProbeRank_interventionTable_iff _ _ (injective f g) (injective f g),
    hasProbeRank_interventionTable_iff _ _ (hr _) (hl _), shift_defect, Nat.mul_zero]
  exact ⟨Nat.mul_pos (NeZero.pos _) (defect f g h le_rfl), Nat.not_succ_le_zero _⟩

end MPOTensor.RegisterSwap

end

end
