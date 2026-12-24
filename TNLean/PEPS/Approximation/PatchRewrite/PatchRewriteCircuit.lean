/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Party.Original.Sequence
public import TNLean.PEPS.Approximation.PatchRewrite.PatchRewriteMonomials
public import QICLean.Analysis.Norm.MatrixKroneckerContraction
public import QICLean.Circuit.Party.Syntax.OriginalCircuit
public import QICLean.Circuit.Party.Syntax.RestrictMonomial

/-!
# The small-patch rewrite as one gate of the specified parties

The second assertion of Lemma 6.3 `lem:small-rewrite` of the polynomial-PEPS manuscript says that
the small-patch rewrite is a bounded change: a polynomial sum of monomials allowed by Theorem 5.2
on the specified list of parties, accurate on the reference vectors to `O(L^{-20})`
(`SmallPatchRewrite.exists_allowed_monomial_approx_refVec`). This file reads that sum as an
original circuit with at most one nonprivate gate whose participants lie in the specified list
(`SmallPatchRewrite.exists_originalCircuit_refVec`), the form in which the changes of the
protocol of Proposition 7.1 are composed.

Two facts make the sum one gate of the specified parties.

* Outside the specified parties the output of the gate has the basis of the old frame
  (`SmallPatchRewrite.gateSystem_eq_of_notMem`): an affected tag is held by a specified party,
  and a raw site whose owner changes lies in a patch footprint, where both owners are specified
  (conditions (ii) and (iv)).
* Every monomial of the expansion uses only specified parties.

The gate is followed by a relabelling of the bases (no gate) from its output to the registers of
the new frame, which differ from it only by one-point tag factors of the affected holes at the
other parties.

## Main results

* `EncodedFrame.SmallPatchRewrite.gateSystem_eq_of_notMem`
* `EncodedFrame.SmallPatchRewrite.exists_originalCircuit_refVec_isSourceBounded`: the gate, with
  at most `2b` pair sources in every monomial (Theorem 5.2, item 3, `04-compression.tex`,
  lines 143–147).
* `EncodedFrame.SmallPatchRewrite.exists_originalCircuit_refVec`: the same without the
  pair-source bound.

## References

* Polynomial-PEPS manuscript (September 24, 2026), Lemma 6.3 `lem:small-rewrite`,
  `05-frames.tex`, lines 188–218; original circuits, `04-compression.tex`, lines 21–43; the
  gates of Proposition 7.1, `06-geometry.tex`, lines 574–583.
-/

@[expose] public section

noncomputable section

section PartyGateSourceBound

open Matrix ManyBody QuantumCircuit.Party
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.PairEffect

variable {P : Type} [DecidableEq P]

variable [Fintype P] {X Y : P → Type} [∀ p, Fintype (X p)] [∀ p, DecidableEq (X p)]
  [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)]

omit [∀ p, DecidableEq (Y p)] in
/-- **Placing a matrix on a region does not decrease its norm** when the region has a
complement configuration: the matrix is a submatrix of its placement. -/
theorem norm_le_norm_placeBetween (D : Finset P) (hXY : ∀ v ∉ D, Y v = X v)
    (K : Matrix (RegionConfig Y D) (RegionConfig X D) ℂ) (z : ComplConfig X D) :
    ‖K‖ ≤ ‖placeBetween D hXY K‖ := by
  classical
  have hK : K = (placeBetween D hXY K).submatrix
      (fun a ↦ (cutEquiv Y D).symm (a, complCast hXY z)) (fun b ↦ (cutEquiv X D).symm (b, z)) := by
    ext a b
    exact (placeBetween_apply_cutEquiv_symm hXY K a b z).symm
  conv_lhs => rw [hK]
  refine l2_opNorm_submatrix_le_of_injective _ (fun a a' h ↦ ?_) (fun b b' h ↦ ?_)
  · simpa using congrArg Prod.fst ((cutEquiv Y D).symm.injective h)
  · simpa using congrArg Prod.fst ((cutEquiv X D).symm.injective h)

/-- The configurations of a one-party region are those of its party. -/
def singletonConfigEquiv (T : P → Type) {S : Finset P} {p : P} (hS : S = {p}) :
    RegionConfig T S ≃ T p where
  toFun y := y ⟨p, hS ▸ Finset.mem_singleton_self p⟩
  invFun a v := cast (congrArg T (Finset.mem_singleton.mp (hS ▸ v.property)).symm) a
  left_inv y := by
    funext v
    obtain ⟨v, hv⟩ := v
    obtain rfl := Finset.mem_singleton.mp (hS ▸ hv)
    rfl
  right_inv _ := rfl

omit [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)] in
/-- A matrix on a one-party region, read on its party and placed back at that party, is the
matrix placed on the region. -/
theorem placeBetween_submatrix_singletonConfigEquiv {S : Finset P} {p : P} (hS : S = {p})
    (hY : ∀ v ∉ S, Y v = X v) (K : Matrix (RegionConfig Y S) (RegionConfig X S) ℂ) :
    placeBetween {p} (fun v hv ↦ hY v (hS ▸ hv))
        ((reindex (singletonConfigEquiv Y hS) (singletonConfigEquiv X hS) K).submatrix
          (fun y ↦ y ⟨p, Finset.mem_singleton_self p⟩)
          (fun x ↦ x ⟨p, Finset.mem_singleton_self p⟩)) =
      placeBetween S hY K := by
  subst hS
  congr 1
  ext y x
  simp only [submatrix_apply, reindex_apply]
  congr 1 <;> exact (singletonConfigEquiv _ rfl).left_inv _

end TNLean.PEPS.PairEffect

namespace QuantumCircuit.Party.WeightedGate

open TNLean.PEPS.PairEffect

variable {P : Type} [Fintype P] [DecidableEq P] {X Y : P → Type} [∀ p, Fintype (X p)]
  [∀ p, DecidableEq (X p)] [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)]

/-- **A contraction with allowed monomials on a set of parties is one gate of these parties.** A
weighted gate `g` on the cell `S` whose monomials are allowed and whose matrix is a contraction,
placed on `S`, is the operator of an original circuit with at most one nonprivate gate, whose
participants lie in `S`, and whose expansion has the coefficients and the monomials of `g`. If `S`
has a single party, the circuit is a contraction of that party. Polynomial-PEPS manuscript,
`04-compression.tex`, lines 21–43 and 199–208. -/
theorem exists_originalCircuit_of_norm_le_one (S : Finset P) (hY : ∀ v ∉ S, Y v = X v)
    (g : WeightedGate S X Y) (hA : WeightedGate.IsAllowed g) (hN : ‖WeightedGate.ev g ()‖ ≤ 1) :
    ∃ c : OriginalCircuit X Y,
      c.op = placeBetween S hY (WeightedGate.ev g ()) ∧
      c.nonprivateCount ≤ 1 ∧ (∀ i, (↑(c.participants i) : Set P) ⊆ ↑S) ∧
      (∀ (r : ℕ) (s : ℝ), (∀ t ∈ g.terms, t.2.effectCount ≤ r) →
        (g.terms.map fun t ↦ ‖t.1‖).sum ≤ s → c.IsExpansionBounded r s) ∧
      (∀ K : ℕ, g.terms.length ≤ K → c.IsMonomialBounded K) ∧
      ∀ r : ℕ, (∀ t ∈ g.terms, t.2.sourceCount ≤ r) → c.IsSourceBounded r := by
  by_cases hC : S.card = 1
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hC
    have hYp : ∀ v ≠ p, Y v = X v := fun v hv ↦ hY v (by simpa [hp] using hv)
    let U := reindex (singletonConfigEquiv Y hp) (singletonConfigEquiv X hp) (WeightedGate.ev g ())
    have hU1 : ‖U‖ ≤ 1 := (l2_opNorm_reindex_le _ _ _).trans hN
    refine ⟨OriginalCircuit.localOp p hYp U hU1, ?_, by simp, fun i ↦ i.elim, fun _ _ _ _ ↦ trivial,
      fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
    rw [OriginalCircuit.op_localOp]
    exact placeBetween_submatrix_singletonConfigEquiv hp hY _
  · exact ⟨OriginalCircuit.gate S hY (OriginalGate.ofWeightedGate g hC hA hN), by
      rw [OriginalCircuit.op_gate]; rfl, by simp, fun _ ↦ subset_rfl, fun _ _ hr hs ↦ ⟨hr, hs⟩,
      fun _ hK ↦ hK, fun _ hr ↦ hr⟩

/-- **A sum of monomials on a set of parties as one gate, with its pair sources.** Let
`g = ∑_ξ c_ξ M_ξ` be a weighted gate on a cell `D` whose monomials are allowed and use only the
parties of `S ⊆ D`, the bases outside `S` being equal, and let the gate placed on its cell be a
contraction. Then the gate is the operator of an original circuit with at most one nonprivate gate,
whose participants lie in `S`. Its expansion has the coefficients and the monomials of `g`, read on
the parties of `S`, so the pair-effect and coefficient bounds of `g`, its number of monomials and
the number of pair sources of every monomial are kept. If `S` has a single party, the circuit is a
contraction of that party.

Polynomial-PEPS manuscript, `04-compression.tex`, lines 21–43, 143–147 and 199–208, and
`06-geometry.tex`, lines 574–583. -/
theorem exists_originalCircuit_isSourceBounded {D : Finset P} (S : Finset P) (hSD : S ⊆ D)
    (hY : ∀ v ∉ S, Y v = X v) (g : WeightedGate D X Y) (hA : WeightedGate.IsAllowed g)
    (hU : ∀ t ∈ g.terms, t.2.UsesOnly S)
    (hN : ‖placeBetween D (fun v hv ↦ hY v fun h ↦ hv (hSD h)) (WeightedGate.ev g ())‖ ≤ 1) :
    ∃ c : OriginalCircuit X Y,
      c.op = placeBetween D (fun v hv ↦ hY v fun h ↦ hv (hSD h)) (WeightedGate.ev g ()) ∧
      c.nonprivateCount ≤ 1 ∧ (∀ i, (↑(c.participants i) : Set P) ⊆ ↑S) ∧
      (∀ (r : ℕ) (s : ℝ), (∀ t ∈ g.terms, t.2.effectCount ≤ r) →
        (g.terms.map fun t ↦ ‖t.1‖).sum ≤ s → c.IsExpansionBounded r s) ∧
      c.IsMonomialBounded g.terms.length ∧
      ∀ r : ℕ, (∀ t ∈ g.terms, t.2.sourceCount ≤ r) → c.IsSourceBounded r := by
  set g' := g.restrict S hSD hU
  have hop : placeBetween D (fun v hv ↦ hY v fun h ↦ hv (hSD h)) (WeightedGate.ev g ()) =
      placeBetween S hY (WeightedGate.ev g' ()) := by
    have h := WeightedGate.op_gate_restrict S hSD g hU (fun v hv ↦ hY v fun h ↦ hv (hSD h)) hY
    rw [PartyCircuit.op_gate, PartyCircuit.op_gate] at h
    exact h
  by_cases hN' : ‖WeightedGate.ev g' ()‖ ≤ 1
  · obtain ⟨c, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_originalCircuit_of_norm_le_one S hY g'
      (WeightedGate.isAllowed_restrict S hSD hU hA) hN'
    refine ⟨c, h₁.trans hop.symm, h₂, h₃, fun r s hr hs ↦ h₄ r s (fun t ht ↦ ?_) ?_,
      h₅ _ (WeightedGate.length_terms_restrict S hSD g hU).le, fun r hr ↦ h₆ r fun t ht ↦ ?_⟩
    · obtain ⟨t', ht', h⟩ := WeightedGate.exists_mem_terms_of_mem_restrict S hSD (h := hU) ht
      rw [h]
      exact (Monomial.effectCount_restrict S hSD t'.2 (hU t' ht')).trans_le (hr t' ht')
    · have h := congrArg (List.map fun z : ℂ ↦ ‖z‖) (WeightedGate.map_fst_terms_restrict S hSD g hU)
      simp only [List.map_map] at h
      exact (congrArg List.sum h).trans_le hs
    · obtain ⟨t', ht', h⟩ := WeightedGate.exists_mem_terms_of_mem_restrict S hSD (h := hU) ht
      rw [h]
      exact (Monomial.sourceCount_restrict S hSD t'.2 (hU t' ht')).trans_le (hr t' ht')
  · -- The gate on `S` is not a contraction, so the configurations outside `S` do not exist, and
    -- neither do the configurations of all parties: the operator vanishes, and the gate with no
    -- monomials realizes it.
    have hE : IsEmpty (Config X) :=
      ⟨fun x ↦ hN' ((norm_le_norm_placeBetween S hY _ fun v ↦ x v).trans (hop ▸ hN))⟩
    obtain ⟨c, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_originalCircuit_of_norm_le_one S hY
      (⟨[]⟩ : WeightedGate S X Y) (fun _ h ↦ absurd h List.not_mem_nil)
      (by simp [WeightedGate.ev])
    refine ⟨c, ?_, h₂, h₃, fun r s _ hs ↦ ?_, h₅ _ (Nat.zero_le _), fun r _ ↦ h₆ r fun _ h ↦
      absurd h List.not_mem_nil⟩
    · ext _ x
      exact isEmptyElim x
    · refine c.isExpansionBounded_mono (h₄ r 0 (fun _ h ↦ absurd h List.not_mem_nil) le_rfl) le_rfl
        ((List.sum_nonneg fun _ h ↦ ?_).trans hs)
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp h
      exact norm_nonneg _

/-- **A sum of monomials using a set of parties is one gate of these parties.** The conclusion of
`exists_originalCircuit_isSourceBounded` without the pair-source bound: an original circuit with
the operator of the gate, at most one nonprivate gate, whose participants lie in `S`, and the
pair-effect, coefficient and monomial bounds of the sum.

Polynomial-PEPS manuscript, `04-compression.tex`, lines 21–43 and 199–208, and
`06-geometry.tex`, lines 574–583. -/
theorem exists_originalCircuit {D : Finset P} (S : Finset P) (hSD : S ⊆ D)
    (hY : ∀ v ∉ S, Y v = X v) (g : WeightedGate D X Y) (hA : WeightedGate.IsAllowed g)
    (hU : ∀ t ∈ g.terms, t.2.UsesOnly S)
    (hN : ‖placeBetween D (fun v hv ↦ hY v fun h ↦ hv (hSD h)) (WeightedGate.ev g ())‖ ≤ 1) :
    ∃ c : OriginalCircuit X Y,
      c.op = placeBetween D (fun v hv ↦ hY v fun h ↦ hv (hSD h)) (WeightedGate.ev g ()) ∧
      c.nonprivateCount ≤ 1 ∧ (∀ i, (↑(c.participants i) : Set P) ⊆ ↑S) ∧
      (∀ (r : ℕ) (s : ℝ), (∀ t ∈ g.terms, t.2.effectCount ≤ r) →
        (g.terms.map fun t ↦ ‖t.1‖).sum ≤ s → c.IsExpansionBounded r s) ∧
      c.IsMonomialBounded g.terms.length := by
  obtain ⟨c, h₁, h₂, h₃, h₄, h₅, -⟩ :=
    exists_originalCircuit_isSourceBounded S hSD hY g hA hU hN
  exact ⟨c, h₁, h₂, h₃, h₄, h₅⟩

end QuantumCircuit.Party.WeightedGate

end PartyGateSourceBound

open Matrix ManyBody QuantumCircuit.Party
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.EncodedFrame

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} {pos : ι → ℝ × ℝ} {Party : Type}
  [Fintype Party] [DecidableEq Party]

namespace SmallPatchRewrite

variable (R : SmallPatchRewrite pos q Party)

omit [Fintype Party] in
/-- **Outside the specified parties the output of the gate is the old frame.** Under the
conditions of Lemma 6.3, at a party outside the specified list the tags of the gate output are
those of the old frame by construction, and the raw sites it owns are the same in both frames:
a raw site whose owner changes lies in a patch footprint (condition (ii)), where both its owners
are specified (condition (iv)).

Polynomial-PEPS manuscript, Lemma 6.3, `05-frames.tex`, lines 193–207. -/
theorem gateSystem_eq_of_notMem (hR : R.Conditions) {v : Party} (hv : v ∉ R.parties) :
    R.gateSystem q v = R.oldFrame.system v := by
  refine congrArg₂ (· × ·) (R.gateTag_of_notMem hv)
    (Sheet.system_eq_of_owner_iff (S := ⟨R.ownerOld⟩) (S' := ⟨R.ownerNew⟩) fun x ↦ ?_)
  by_cases hx : R.ownerOld x = R.ownerNew x
  · change R.ownerNew x = v ↔ R.ownerOld x = v
    rw [hx]
  obtain ⟨h₁, h₂⟩ := hR.raw_owners_mem x
    (Finset.mem_union_left _ (innerUnion_subset_footprint _ (hR.changed_mem x hx)))
  exact ⟨fun h ↦ absurd (h ▸ h₂) hv, fun h ↦ absurd (h ▸ h₁) hv⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem placeBetween_univ {X Y : Party → Type} [∀ p, DecidableEq (X p)]
    (h : ∀ v ∉ (Finset.univ : Finset Party), Y v = X v)
    (K : Matrix (RegionConfig Y Finset.univ) (RegionConfig X Finset.univ) ℂ) :
    placeBetween Finset.univ h K = K.submatrix (univConfigEquiv Y) (univConfigEquiv X) := by
  ext y x
  rw [placeBetween_apply, ite_eq_left fun v hv ↦ absurd (Finset.mem_univ v) hv]
  rfl

variable [NeZero q]

/-- **Lemma 6.3, the small-patch rewrite as one gate, with its pair sources.** In the setting of
`exists_allowed_monomial_approx_refVec`, there are a contraction `M_30` with
`‖M_30 - M‖ ≤ L^{-30}` and `‖M_30 Ω_{F_old} - Ω_{F_new}‖ ≤ (2b + 1) L^{-20}`, and an original
circuit from the registers of `F_old` to those of `F_new` whose operator is `M_30` in canonical
coordinates. It has at most one nonprivate gate, every participant of each of its gates lies in
the specified list of at most `b` parties, and its gate expansion has at most `K L^e` allowed
monomials, each with at most `2b` normalized pair effects and at most `2b` pair sources, and
coefficients of total modulus at most `K L^e`, with `K` and `e` as in
`exists_allowed_monomial_approx_polynomial` for `a = 30`.

Polynomial-PEPS manuscript, Lemma 6.3 `lem:small-rewrite`, `05-frames.tex`, lines 188–218;
Theorem 5.2, item 3, `04-compression.tex`, lines 143–147. -/
theorem exists_originalCircuit_refVec_isSourceBounded (hR : R.Conditions) {C c b L : ℕ}
    (hL : 1 ≤ L) (hnew : ∀ h ∈ R.newAffected, Fintype.card h.patch.Tag ≤ C * L ^ c)
    (hpatch : ∀ P ∈ R.patches, Fintype.card P.Tag ≤ C * L ^ c)
    (hold : ∀ h ∈ R.oldAffected, Fintype.card h.patch.Tag ≤ C * L ^ c)
    (hm : R.patches.length ≤ b) (hrold : R.oldAffected.length ≤ b)
    (hrnew : R.newAffected.length ≤ b) (hparties : R.parties.card ≤ b)
    {Ω : EuclideanSpace ℂ (ι → Fin q)} (hΩ : ‖Ω‖ ≤ 1)
    (hεpatch : ∀ P ∈ R.patches, ‖toEuclideanLin P.proj Ω - Ω‖ ≤ ((L : ℝ) ^ 60)⁻¹)
    (hεold : ∀ h ∈ R.oldAffected, ‖toEuclideanLin h.patch.proj Ω - Ω‖ ≤ ((L : ℝ) ^ 60)⁻¹) :
    ∃ (w : OriginalCircuit R.oldFrame.system R.newFrame.system)
      (Ma : Matrix R.newFrame.Layout R.oldFrame.Layout ℂ), ‖Ma‖ ≤ 1 ∧
      ‖Ma - R.rewrite‖ ≤ ((L : ℝ) ^ 30)⁻¹ ∧
      ‖toEuclideanLin Ma (R.oldFrame.refVec Ω) - R.newFrame.refVec Ω‖ ≤
        (2 * b + 1) * ((L : ℝ) ^ 20)⁻¹ ∧
      w.op = reindex R.newFrame.configEquiv.symm R.oldFrame.configEquiv.symm Ma ∧
      w.nonprivateCount ≤ 1 ∧ (∀ g, (↑(w.participants g) : Set Party) ⊆ ↑R.parties) ∧
      w.IsExpansionBounded (2 * b) ((C + 1) ^ (3 * b) * (16 * b ^ 2 * (C + 1) ^ (6 * b) + 1) ^
        (2 * b) * L ^ (3 * b * c + 4 * b * (3 * b * c + 30)) : ℕ) ∧
      w.IsMonomialBounded ((C + 1) ^ (3 * b) * (16 * b ^ 2 * (C + 1) ^ (6 * b) + 1) ^ (2 * b) *
        L ^ (3 * b * c + 4 * b * (3 * b * c + 30))) ∧
      w.IsSourceBounded (2 * b) := by
  obtain ⟨-, g, hG, hGp, Ma, hMa1, hMa, href, hz⟩ :=
    R.exists_allowed_monomial_approx_refVec hR hL hnew hpatch hold hm hrold hrnew hparties hΩ
      hεpatch hεold
  have hY : ∀ v ∉ R.parties, R.gateSystem q v = R.oldFrame.system v :=
    fun v hv ↦ R.gateSystem_eq_of_notMem hR hv
  have hN : ‖placeBetween Finset.univ (fun v hv ↦ hY v fun h ↦ hv (Finset.subset_univ _ h))
      (WeightedGate.ev g ())‖ ≤ 1 := by
    rw [placeBetween_univ, hz]
    exact (l2_opNorm_submatrix_le_of_injective _ (univConfigEquiv _).injective
      (univConfigEquiv _).injective).trans ((l2_opNorm_reindex_le _ _ _).trans hMa1)
  obtain ⟨w, hw, hcount, hpart, hexp, hmono, hsrc⟩ :=
    WeightedGate.exists_originalCircuit_isSourceBounded R.parties (Finset.subset_univ _) hY g
      (fun t ht ↦ (hGp t ht).2.1) (fun t ht ↦ (hGp t ht).2.2.1) hN
  let e : ∀ s, R.newFrame.system s ≃ R.gateSystem q s :=
    fun s ↦ (R.gateTagEquiv hR s).prodCongr (Equiv.refl _)
  refine ⟨w.comp (OriginalCircuit.relabel e), Ma, hMa1, hMa, href, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨hsrc _ fun t ht ↦ (hGp t ht).2.2.2.1,
      OriginalCircuit.isSourceBounded_of_nonprivateCount_eq_zero
        (OriginalCircuit.nonprivateCount_relabel e) _⟩⟩
  · rw [OriginalCircuit.op_comp, OriginalCircuit.op_relabel, PEquiv.toMatrix_toPEquiv_mul, hw,
      placeBetween_univ, hz]
    ext y x
    simp [reindex_apply, gateConfigEquiv, oldConfigEquiv, univConfigEquiv, e]
  · rw [OriginalCircuit.nonprivateCount_comp, OriginalCircuit.nonprivateCount_relabel, add_zero]
    exact hcount
  · rintro (i | i)
    · exact hpart i
    · exact OriginalCircuit.forall_participants_of_nonprivateCount_eq_zero
        (Q := fun D ↦ (↑D : Set Party) ⊆ ↑R.parties) (OriginalCircuit.nonprivateCount_relabel e) i
  · refine hexp _ _ (fun t ht ↦ (hGp t ht).2.2.2.2) ?_
    refine (List.sum_le_length_nsmul _ 1 fun x hx ↦ ?_).trans ?_
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact (hGp t ht).1
    · rw [List.length_map, nsmul_eq_mul, mul_one]
      exact_mod_cast hG
  · exact OriginalCircuit.isExpansionBounded_of_nonprivateCount_eq_zero
      (OriginalCircuit.nonprivateCount_relabel e) _ _
  · exact w.isMonomialBounded_mono hmono hG
  · exact OriginalCircuit.isMonomialBounded_of_nonprivateCount_eq_zero
      (OriginalCircuit.nonprivateCount_relabel e) _

/-- **Lemma 6.3, the small-patch rewrite as one gate.** In the setting of
`exists_allowed_monomial_approx_refVec`, there are a contraction `M_30` with
`‖M_30 - M‖ ≤ L^{-30}` and `‖M_30 Ω_{F_old} - Ω_{F_new}‖ ≤ (2b + 1) L^{-20}`, and an original
circuit from the registers of `F_old` to those of `F_new` whose operator is `M_30` in canonical
coordinates. It has at most one nonprivate gate, every participant of each of its gates lies in
the specified list of at most `b` parties, and its gate expansion has at most `K L^e` allowed
monomials, each with at most `2b` normalized pair effects, and coefficients of total modulus at
most `K L^e`, with `K` and `e` as in `exists_allowed_monomial_approx_polynomial` for `a = 30`.

Polynomial-PEPS manuscript, Lemma 6.3 `lem:small-rewrite`, `05-frames.tex`, lines 188–218;
original circuits, `04-compression.tex`, lines 21–43; the gates of Proposition 7.1,
`06-geometry.tex`, lines 574–583. -/
theorem exists_originalCircuit_refVec (hR : R.Conditions) {C c b L : ℕ}
    (hL : 1 ≤ L) (hnew : ∀ h ∈ R.newAffected, Fintype.card h.patch.Tag ≤ C * L ^ c)
    (hpatch : ∀ P ∈ R.patches, Fintype.card P.Tag ≤ C * L ^ c)
    (hold : ∀ h ∈ R.oldAffected, Fintype.card h.patch.Tag ≤ C * L ^ c)
    (hm : R.patches.length ≤ b) (hrold : R.oldAffected.length ≤ b)
    (hrnew : R.newAffected.length ≤ b) (hparties : R.parties.card ≤ b)
    {Ω : EuclideanSpace ℂ (ι → Fin q)} (hΩ : ‖Ω‖ ≤ 1)
    (hεpatch : ∀ P ∈ R.patches, ‖toEuclideanLin P.proj Ω - Ω‖ ≤ ((L : ℝ) ^ 60)⁻¹)
    (hεold : ∀ h ∈ R.oldAffected, ‖toEuclideanLin h.patch.proj Ω - Ω‖ ≤ ((L : ℝ) ^ 60)⁻¹) :
    ∃ (w : OriginalCircuit R.oldFrame.system R.newFrame.system)
      (Ma : Matrix R.newFrame.Layout R.oldFrame.Layout ℂ), ‖Ma‖ ≤ 1 ∧
      ‖Ma - R.rewrite‖ ≤ ((L : ℝ) ^ 30)⁻¹ ∧
      ‖toEuclideanLin Ma (R.oldFrame.refVec Ω) - R.newFrame.refVec Ω‖ ≤
        (2 * b + 1) * ((L : ℝ) ^ 20)⁻¹ ∧
      w.op = reindex R.newFrame.configEquiv.symm R.oldFrame.configEquiv.symm Ma ∧
      w.nonprivateCount ≤ 1 ∧ (∀ g, (↑(w.participants g) : Set Party) ⊆ ↑R.parties) ∧
      w.IsExpansionBounded (2 * b) ((C + 1) ^ (3 * b) * (16 * b ^ 2 * (C + 1) ^ (6 * b) + 1) ^
        (2 * b) * L ^ (3 * b * c + 4 * b * (3 * b * c + 30)) : ℕ) ∧
      w.IsMonomialBounded ((C + 1) ^ (3 * b) * (16 * b ^ 2 * (C + 1) ^ (6 * b) + 1) ^ (2 * b) *
        L ^ (3 * b * c + 4 * b * (3 * b * c + 30))) := by
  obtain ⟨w, Ma, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ :=
    R.exists_originalCircuit_refVec_isSourceBounded hR hL hnew hpatch hold hm hrold hrnew hparties
      hΩ hεpatch hεold
  exact ⟨w, Ma, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

end SmallPatchRewrite

end TNLean.PEPS.EncodedFrame
