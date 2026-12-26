/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.SupportAlgebra.GNVWRegroupingEquiv
import TNLean.QCA.QuasiLocal.SiteQuasiLocalCommutant

/-!
# Heterogeneous split-register QCA realizing arbitrary rational GNVW index

For arbitrary positive integers \(p, q \ge 1\) and an arbitrary site-dependent stationary
dimension profile \(c \colon \mathbb Z \to \mathbb N\) (`∀ y, NeZero (c y)`), consider the
heterogeneous cell structure \(d(y) = p \cdot c(y) \cdot q\). Splitting each cell into three
sub-registers \(\mathbb C^p \otimes \mathbb C^{c(y)} \otimes \mathbb C^q\), shifting the
\(p\)-register left by one site, keeping the site-dependent \(c(y)\)-register fixed, and shifting
the \(q\)-register right by one site defines a nearest-neighbour star-automorphism of the
site-dependent quasi-local C⋆-algebra \(\mathcal A(d)\).

Direct computation of its even support algebra at cut \(0\) shows that
\(\mathcal R_0 \cong M_{p^2 c(0)}(\mathbb C)\), whence its site-dependent GNVW index equals
\(p / q \in \mathbb Q_{>0}\), independently of the profile \(c\). Instantiating with \(p = 3\),
\(q = 2\), and the alternating profile \(c(2x) = 1\), \(c(2x+1) = 2\) yields a concrete
non-homogeneous chain with \(d(2x) = 6\), \(d(2x+1) = 12\) and non-integer GNVW index \(3 / 2\).

## References

* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Section 7.2, equation `dimtransfer`,
  lines 1317--1329.
-/

@[expose] public section

open scoped ComplexOrder
open SpinSystem hiding LocalAlgebra AlgebraicLocalAlgebra QuasiLocalAlgebra
  localObservable quasiLocalObservable matrixToQuasiLocalObservable PropagatesWithin

namespace SiteDependentChain

/-! ### Split-register cell structure and sub-cell shift -/

/-- Site-dependent dimension function \(d(y) = p \cdot c(y) \cdot q\) combining a left-moving
register of dimension \(p\), an arbitrary site-dependent stationary register \(c(y)\), and a
right-moving register of dimension \(q\). -/
def splitDim (p q : ℕ) (c : ℤ → ℕ) (y : ℤ) : ℕ := p * c y * q

instance instNeZeroSplitDim (p q : ℕ) [NeZero p] [NeZero q] (c : ℤ → ℕ) [∀ y, NeZero (c y)]
    (y : ℤ) : NeZero (splitDim p q c y) := by
  unfold splitDim; infer_instance

/-- The dimensions of the three registers `p`, `c y` and `q` of cell `y`. -/
def subDim (p q : ℕ) (c : ℤ → ℕ) (s : ℤ × Fin 3) : ℕ := ![p, c s.1, q] s.2

instance instNeZeroSubDim (p q : ℕ) [NeZero p] [NeZero q] (c : ℤ → ℕ) [∀ y, NeZero (c y)]
    (s : ℤ × Fin 3) : NeZero (subDim p q c s) := by
  obtain ⟨y, k⟩ := s
  fin_cases k
  exacts [‹NeZero p›, ‹∀ y, NeZero (c y)› y, ‹NeZero q›]

/-- The first registers move one cell to the left, the last ones move one cell to the right, and the
middle ones stay. -/
def shiftSubcell : ℤ × Fin 3 ≃ ℤ × Fin 3 where
  toFun s := (s.1 + ![-1, 0, 1] s.2, s.2)
  invFun s := (s.1 - ![-1, 0, 1] s.2, s.2)
  left_inv _ := by simp
  right_inv _ := by simp

lemma subDim_shiftSubcell (p q : ℕ) (c : ℤ → ℕ) (s : ℤ × Fin 3) :
    subDim p q c (shiftSubcell s) = subDim p q c s := by
  obtain ⟨y, k⟩ := s
  fin_cases k <;> simp [subDim, shiftSubcell]

/-- A label of cell `y` as the labels of its three registers. -/
def siteTupleEquiv (p q : ℕ) (c : ℤ → ℕ) (y : ℤ) :
    Fin (splitDim p q c y) ≃ ((k : Fin 3) → Fin (subDim p q c (y, k))) :=
  (finProdFinEquiv.symm.trans (finProdFinEquiv.symm.prodCongr (Equiv.refl _))).trans
    { toFun := fun t ↦ Fin.cons t.1.1 (Fin.cons t.1.2 (Fin.cons t.2 finZeroElim))
      invFun := fun f ↦ ((f 0, f 1), f 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by funext k; fin_cases k <;> rfl }

section Registers

variable (p q : ℕ) (c : ℤ → ℕ) (σ : ℤ × Fin 3 ≃ ℤ × Fin 3)
  (hσ : ∀ s, subDim p q c (σ s) = subDim p q c s)

/-- A label of cell `y` as the labels of its three registers, placed at their images under `σ`. -/
def movedRegistersEquiv (y : ℤ) :
    Fin (splitDim p q c y) ≃ ((s : {s // (σ.symm s).1 = y}) → Fin (subDim p q c s)) :=
  (siteTupleEquiv p q c y).trans
    { toFun f s := Fin.cast (by
        obtain ⟨s, rfl⟩ := s
        exact (hσ (σ.symm s)).symm.trans (congrArg _ (σ.apply_symm_apply s))) (f (σ.symm s).2)
      invFun g k := Fin.cast (hσ (y, k)) (g ⟨σ (y, k), by simp⟩)
      left_inv f := by
        funext k
        have h (s : ℤ × Fin 3) (hs : s = (y, k)) : (f s.2).val = (f k).val := by subst hs; rfl
        exact Fin.ext (h _ (σ.symm_apply_apply _))
      right_inv g := by
        funext ⟨s, hs⟩
        have h (t) (ht) (hts : t = s) : (g ⟨t, ht⟩).val = (g ⟨s, hs⟩).val := by subst hts; rfl
        exact Fin.ext (h (σ (y, (σ.symm s).2)) (by simp)
          (by subst hs; exact σ.apply_symm_apply s)) }

/-- The images under `σ` of the registers of the cells of `Λ`. -/
def movedRegisters (Λ : Finset ℤ) : Finset (ℤ × Fin 3) :=
  (Λ ×ˢ (Finset.univ : Finset (Fin 3))).map σ.toEmbedding

lemma mem_movedRegisters (Λ : Finset ℤ) (s : ℤ × Fin 3) :
    s ∈ movedRegisters σ Λ ↔ (σ.symm s).1 ∈ Λ := by
  simp [movedRegisters, Finset.mem_map_equiv]

variable [NeZero p] [NeZero q] [∀ y, NeZero (c y)]

/-- The quasi-local algebra of the cells is the one of the registers, those of each cell being
placed at their images under `σ`. -/
noncomputable def registerEquiv :
    QuasiLocalAlgebra (splitDim p q c) ≃⋆ₐ[ℂ]
      SpinSystem.QuasiLocalAlgebra fun s ↦ Fin (subDim p q c s) :=
  quasiLocalEquivOfFibers (movedRegistersEquiv p q c σ hσ) (mem_movedRegisters σ)

lemma registerEquiv_range (Λ : Finset ℤ) :
    (quasiLocalObservable (splitDim p q c) Λ).range.map (complHom (registerEquiv p q c σ hσ)) =
      (SpinSystem.quasiLocalObservable (fun s ↦ Fin (subDim p q c s)) (movedRegisters σ Λ)).range :=
  quasiLocalEquivOfFibers_range _ _ Λ

end Registers

variable (p q : ℕ) [NeZero p] [NeZero q] (c : ℤ → ℕ) [∀ y, NeZero (c y)]

/-- The nearest-neighbour automorphism of the site-dependent quasi-local algebra that shifts the
`p`-registers left, keeps the `c y`-registers and shifts the `q`-registers right, on the cell
dimensions \(d(y) = p \cdot c(y) \cdot q\): the registers of every cell are placed at their images,
and the result is read as an observable of the cells. -/
noncomputable def splitRegisterQCA :
    QuasiLocalAlgebra (splitDim p q c) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (splitDim p q c) :=
  (registerEquiv p q c shiftSubcell (subDim_shiftSubcell p q c)).trans
    (registerEquiv p q c (Equiv.refl _) fun _ ↦ rfl).symm

/-- The observables of a set of registers, inside the quasi-local algebra of the cells. -/
private noncomputable abbrev registerAlgebra (S : Finset (ℤ × Fin 3)) :
    StarSubalgebra ℂ (QuasiLocalAlgebra (splitDim p q c)) :=
  (SpinSystem.quasiLocalObservable (fun s ↦ Fin (subDim p q c s)) S).range.map
    (complHom (registerEquiv p q c (Equiv.refl _) fun _ ↦ rfl).symm)

private lemma registerAlgebra_le {S : Finset (ℤ × Fin 3)} {Λ : Finset ℤ}
    (h : S ⊆ movedRegisters (Equiv.refl _) Λ) :
    registerAlgebra p q c S ≤ (quasiLocalObservable (splitDim p q c) Λ).range := by
  refine (StarSubalgebra.map_mono (range_quasiLocalObservable_mono _ h)).trans_eq ?_
  rw [← registerEquiv_range p q c (Equiv.refl _) fun _ ↦ rfl, map_complHom_symm_map]

private lemma splitRegisterQCA_range (Λ : Finset ℤ) :
    ((complHom (splitRegisterQCA p q c)).comp (quasiLocalObservable (splitDim p q c) Λ)).range =
      registerAlgebra p q c (movedRegisters shiftSubcell Λ) := by
  rw [splitRegisterQCA, starRange_trans, starRange_comp, registerEquiv_range]

/-- The split-register QCA propagates within \(\{-1, 0, 1\}\). -/
theorem splitRegisterQCA_propagatesWithin :
    PropagatesWithin (splitRegisterQCA p q c) (Finset.Icc (-1) 1) := by
  rintro Λ _ ⟨A, rfl⟩
  refine registerAlgebra_le p q c (fun s hs ↦ ?_)
    ((splitRegisterQCA_range p q c Λ).le (mem_starRange_iff.mpr ⟨A, rfl⟩))
  rw [mem_movedRegisters] at hs ⊢
  refine (SpinChain.mem_regionSumset _ _ _).mpr ⟨_, hs, ![-1, 0, 1] s.2, ?_, by simp [shiftSubcell]⟩
  obtain ⟨y, k⟩ := s
  fin_cases k <;> simp

/-- The GNVW index of the heterogeneous split-register QCA on \(d(y) = p \cdot c(y) \cdot q\)
equals \(p / q \in \mathbb Q_{>0}\), independently of the arbitrary site-dependent stationary
profile \(c \colon \mathbb Z \to \mathbb N\). -/
theorem gnvwIndex_splitRegisterQCA :
    SpinSystem.PropagatesWithin.gnvwIndex (splitRegisterQCA_propagatesWithin p q c) =
      ⟨(p : ℚ) / (q : ℚ), div_pos (by exact_mod_cast NeZero.pos p)
        (by exact_mod_cast NeZero.pos q)⟩ := by
  let hω := splitRegisterQCA_propagatesWithin p q c
  let X (s : ℤ × Fin 3) := Fin (subDim p q c s)
  let SL : Finset (ℤ × Fin 3) := {(-1, 0), (0, 0), (0, 1)}
  let SR : Finset (ℤ × Fin 3) := {(1, 1), (1, 2), (2, 2)}
  have hR0 : SpinSystem.PropagatesWithin.embeddedEvenSupportAlgebra hω 0 =
      registerAlgebra p q c SL :=
    embeddedEvenSupportAlgebra_eq_of_split hω 0 (FR := registerAlgebra p q c SR)
      (registerAlgebra_le p q c (by decide)) (registerAlgebra_le p q c (by decide)) <| by
        rw [splitRegisterQCA_range, ← StarSubalgebra.map_sup,
          ← range_quasiLocalObservable_union X (by decide : Disjoint SL SR)]
        exact congrArg _ (by decide)
  have hCard : Fintype.card (ManyBody.RegionConfig X SL) = p * p * c 0 := by
    rw [Fintype.card_pi]
    simp only [X, Fintype.card_fin]
    rw [Finset.prod_coe_sort SL (subDim p q c), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide), mul_assoc]
    rfl
  let e : ↥(registerAlgebra p q c SL) ≃⋆ₐ[ℂ] Matrix (Fin (p * p * c 0)) (Fin (p * p * c 0)) ℂ :=
    (complEquivMap _ _).symm.trans <|
      ((StarAlgEquiv.ofInjective _ (quasiLocalObservable_injective X SL)).symm.trans
        CStarMatrix.ofMatrixStarAlgEquiv.symm).trans
          (Matrix.reindexStarAlgEquiv ℂ ℂ ((Fintype.equivFin _).trans (finCongr hCard)))
  apply Subtype.ext
  rw [SpinSystem.PropagatesWithin.coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv hω 0
    ((SpinSystem.PropagatesWithin.supportEmbeddingEquiv _ _).trans (by
      change ↥(SpinSystem.PropagatesWithin.embeddedEvenSupportAlgebra hω 0) ≃⋆ₐ[ℂ] _
      rw [hR0]; exact e))]
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hc0 : (c 0 : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne (c 0)
  simp only [mul_zero, Fintype.card_fin, splitDim, Nat.cast_mul]
  field_simp

/-- Concrete non-constant stationary profile alternating between \(1\) and \(2\). -/
def alternatingProfile (y : ℤ) : ℕ := if y % 2 = 0 then 1 else 2

instance instNeZeroAlternatingProfile (y : ℤ) : NeZero (alternatingProfile y) := by
  unfold alternatingProfile; split_ifs <;> exact ⟨by omega⟩

/-- Concrete heterogeneous example: on the alternating chain with \(d(2x) = 6\) and
\(d(2x+1) = 12\), the split-register QCA has non-integer rational GNVW index \(3 / 2\). -/
theorem gnvwIndex_alternating_example :
    (∀ x : ℤ, splitDim 3 2 alternatingProfile (2 * x) = 6 ∧
      splitDim 3 2 alternatingProfile (2 * x + 1) = 12) ∧
    (SpinSystem.PropagatesWithin.gnvwIndex
      (splitRegisterQCA_propagatesWithin 3 2 alternatingProfile) : ℚ) = 3 / 2 := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · have h1 : alternatingProfile (2 * x) = 1 := by simp [alternatingProfile]
    have h2 : alternatingProfile (2 * x + 1) = 2 := by
      simp [alternatingProfile, Int.mul_add_emod_self_left]
    simp [splitDim, h1, h2]
  · exact congrArg Subtype.val (gnvwIndex_splitRegisterQCA 3 2 alternatingProfile)

end SiteDependentChain
