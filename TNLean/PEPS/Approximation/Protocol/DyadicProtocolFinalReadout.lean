/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Guides.DyadicFrozenHoleCount
public import TNLean.PEPS.Approximation.FrameChanges.DyadicProtocolOwners
public import TNLean.PEPS.Approximation.FrameChanges.GuideFramePatchData
public import TNLean.PEPS.Approximation.Protocol.SheetStackReadout

/-!
# The final reference vector of the dyadic protocol

At the end of the protocol of Proposition 7.1 of the polynomial-PEPS manuscript the main guide
is the guide of the unit squares: every site, a cell center `(i + 1/2, j + 1/2)`, reads the label
of its own unit square, held by the unit-square party of that square. The holes of the main frame
sit at grid corners with outer radius below `1/2`, so their encodings are trivial; the other
reference factors, the frozen auxiliary frames and the idle registers, form `Ξ`
(`06-geometry.tex`, lines 669–681). This file instantiates the final regrouping
`EncodedFrame.exists_readoutCircuit_norm` on these parties.

* `DyadicProtocol.exists_reference_changes_of_readoutCircuit`: for any protocol whose
  unit-square parties are the raw owners of a main frame `M` with trivial holes, whose final
  private registers are identified with those of the final regrouping of the stack `M :: Fs`,
  and whose final reference vector is the regrouped reference vector of that stack, the readout
  of the final reference vector is `Ω ⊗ Ξ` with `1 - C L⁻⁵⁷ ≤ ‖Ξ‖ ≤ 1`, given the frame
  constraints of the other sheets at accuracy `L⁻⁶⁰` and at most `C L³` holes on them.

The trajectory of the protocol is not fixed here: the frozen auxiliary frames, the idle registers
and the final reference vector are arbitrary data satisfying the stated identities.

## References

* Polynomial-PEPS manuscript (September 24, 2026), Proposition 7.1 `prop:protocol`, item 4,
  `06-geometry.tex`, lines 39–51, and its proof: the sites at cell centers and the hierarchy
  (lines 62–67), the guides of a level (lines 82–100), the frozen auxiliary holes (lines 653–656)
  and the final reference (lines 669–681).
-/

@[expose] public section

open ManyBody (Config Qudits)
open ManyBody (SquareLatticeVertex)

noncomputable section

namespace TNLean.PEPS.Approximation

open EncodedFrame ManyBody QuantumCircuit.Party Matrix

/-! ### The final reference vector of a protocol -/

namespace DyadicProtocol

variable {L q : ℕ} {P : Type} [Fintype P] [DecidableEq P] (D : DyadicProtocol L q P)

/-- If the unit-square parties of a protocol are given by `own`, the physical output of the party
`own v` has dimension `q`. -/
theorem physicalDimension_eq_of_site_eq {own : SquareLatticeVertex L L → P}
    (hsite : ∀ v, D.site v = own v) (v : SquareLatticeVertex L L) :
    D.physicalDimension (own v) = q := by
  rw [← hsite]
  exact D.physicalDimension_site v

/-- If the unit-square parties of a protocol are given by `own`, every party outside the range
of `own` has a physical output of dimension one. -/
theorem physicalDimension_eq_one_of_site_eq {own : SquareLatticeVertex L L → P}
    (hsite : ∀ v, D.site v = own v) (p : P) (hp : p ∉ Set.range own) :
    D.physicalDimension p = 1 :=
  D.physicalDimension_eq_one p fun ⟨v, hv⟩ => hp ⟨v, (hsite v).symm.trans hv⟩

/-- **The final reference vector of a protocol.** Let the unit-square parties of a protocol be
the raw owners of a main frame `M` with trivial holes, let its final private registers be
identified, through `epriv`, with those of the final regrouping of the stack `M :: Fs` followed by
the idle system `W`, and let its final reference vector be the regrouped reference vector of that
stack with an idle vector of norm one, read through this identification. If `‖Ω‖ = 1`, every hole
of the other sheets satisfies the frame constraint at accuracy `L⁻⁶⁰`, and the other sheets carry
at most `C L³` holes in total, then the readout of the final reference vector is `Ω ⊗ Ξ` with
`1 - C L⁻⁵⁷ ≤ ‖Ξ‖ ≤ 1`.

Polynomial-PEPS manuscript, Proposition 7.1 `prop:protocol`, item 4, `06-geometry.tex`,
lines 43–51, and its proof, lines 653–656 and 669–681. -/
theorem exists_reference_changes_of_readoutCircuit [NeZero q]
    {pos : SquareLatticeVertex L L → ℝ × ℝ} (M : Frame pos q P) (Fs : List (Frame pos q P))
    (W : P → Type) [∀ p, Fintype (W p)] [∀ p, DecidableEq (W p)]
    (hown : Function.Injective M.owner) (hM : ∀ h ∈ M.holes, h.patch.outer = ∅)
    (hsite : ∀ v, D.site v = M.owner v) (epriv : ∀ p, D.privateOutput p ≃ readoutPrivate M Fs W p)
    {Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))} (hΩ : ‖Ω‖ = 1) (hL : 0 < L)
    {C : ℝ}
    (hε : ∀ F ∈ Fs, ∀ h ∈ F.holes, ‖toEuclideanLin h.patch.proj Ω - Ω‖ ≤ ((L : ℝ) ^ 60)⁻¹)
    (hholes : (Fs.map fun F => (F.holes.length : ℝ)).sum ≤ C * (L : ℝ) ^ 3)
    {ξ : EuclideanSpace ℂ (Config W)} (hξ : ‖ξ‖ = 1)
    (href : D.reference D.changes = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.piCongrRight fun p ↦
        (D.finalSystemEquiv p).trans ((Equiv.refl _).prodCongr (epriv p))).symm
        (toEuclideanLin (readoutCircuit D.physicalDimension M Fs W hown
          (D.physicalDimension_eq_of_site_eq hsite)
          (D.physicalDimension_eq_one_of_site_eq hsite)).op (stackRef Ω (M :: Fs) ξ))) :
    ∃ Ξ : EuclideanSpace ℂ (Config D.privateOutput),
      ‖Ξ‖ ≤ 1 ∧ 1 - C / (L : ℝ) ^ 57 ≤ ‖Ξ‖ ∧
        D.readout (D.reference D.changes) = euclideanTensorVector Ω Ξ := by
  have he : ∀ σ v, (D.physicalConfigEquiv σ v : ℕ) = σ (M.owner v) := fun σ v => by
    rw [D.physicalConfigEquiv_apply_val, hsite]
  obtain ⟨Ξ', h1, h2, h3⟩ := exists_readoutCircuit_norm D.physicalDimension M Fs hown
    (D.physicalDimension_eq_of_site_eq hsite) (D.physicalDimension_eq_one_of_site_eq hsite) hM _ he
    hΩ hL hε hholes hξ
  refine ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight epriv).symm Ξ',
    by rwa [LinearIsometryEquiv.norm_map], by rwa [LinearIsometryEquiv.norm_map],
    D.readout_eq_euclideanTensorVector _ Ω _ ?_⟩
  ext ⟨σ, z⟩
  have hc := congrArg (fun y ↦ y (σ, Equiv.piCongrRight epriv z)) h3
  simp only [toEuclideanLin_physicalReadout_apply, euclideanTensorVector_apply] at hc ⊢
  rw [href]
  simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  convert hc using 3
  funext p
  simp [Equiv.arrowProdEquivProdArrow]

end DyadicProtocol

/-! ### The main frame at the last level -/

variable {L k q : ℕ}

/-- The unit square of the hierarchy of `[0, 2 ^ k] ^ 2` at the address of a site, when
`L ≤ 2 ^ k`.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 62–67 and 643–645. -/
def unitSquare (hk : L ≤ 2 ^ k) (v : SquareLatticeVertex L L) : DyadicSquare k :=
  ⟨0, ⟨v.1, lt_of_lt_of_le v.1.isLt (by simpa using hk)⟩,
    ⟨v.2, lt_of_lt_of_le v.2.isLt (by simpa using hk)⟩⟩

theorem toTriple_unitSquare (hk : L ≤ 2 ^ k) (v : SquareLatticeVertex L L) :
    (unitSquare hk v).toTriple = (0, (v.1 : ℕ), (v.2 : ℕ)) :=
  rfl

/-- Distinct sites have distinct unit squares. -/
theorem unitSquare_injective (hk : L ≤ 2 ^ k) : Function.Injective (unitSquare hk) := by
  intro v w h
  have h' := congrArg DyadicSquare.toTriple h
  simp only [toTriple_unitSquare, Prod.mk.injEq, true_and] at h'
  exact Prod.ext (Fin.ext h'.1) (Fin.ext h'.2)

/-- The sites of the square lie at cell centers. -/
theorem isCellCenter_cellCenterPos (v : SquareLatticeVertex L L) :
    IsCellCenter (cellCenterPos L v) :=
  ⟨(v.1 : ℕ), (v.2 : ℕ), by simp [cellCenterPos]⟩

variable {done : Set (ℤ × ℤ)} {S : RepaintedSquare k} {rank : GuideLabel → ℕ}
  {V : Finset (ℝ × ℝ)} {patch : ℝ × ℝ → SquarePatch (cellCenterPos L) q}
  {hV : (V : Set (ℝ × ℝ)).Pairwise fun z z' => Disjoint (patch z).outer (patch z').outer}

end TNLean.PEPS.Approximation
