/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Word expansion of matrix spaces sending a large subspace into a line

Let `S ⊆ M_d(ℂ)` be irreducible and let `U ⊊ ℂ^d` be a subspace with `S U ⊆ ℂ ℓ`, of dimension at
least `2` and codimension at most `2`. Then `dim K ≤ dim (Sⁿ K + K Sⁿ)` for every `K ⊆ S` and every
`n ≥ 0`, so `S` has symmetric word expansion.

For `n ≥ 1` put `T = Sⁿ` and `Y = Sⁿ⁻¹ ℓ`. Irreducibility gives `ℓ ∉ U`, and the restrictions to `U`
of elements of `S` are exactly the maps `φ ⊗ ℓ`, so for every `y ∈ Y` and every functional `φ` on
`U` some element of `T` restricts to `φ ⊗ y`. A space `P` of operators is measured in three layers:
its restriction to `U`; the values at a vector `y` of the elements vanishing on `U`; and the
elements vanishing on `U + ⟨y⟩`. Multiplication by `T` on the left keeps the first layer of `K` and
the nonvanishing of the other two. Multiplication by `T` on the right is estimated according to
whether `Y ⊆ U`, or `Y ⊆ U + ⟨y⟩` for some `y ∈ Y \ U`, or neither.

Source context: arXiv:1708.00029, Theorem 4.1; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank End Dual)

namespace Matrix

section Core

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private theorem finrank_le_of_injOn {E E' : Type*} [AddCommGroup E] [Module F E]
    [AddCommGroup E'] [Module F E'] [FiniteDimensional F E'] (f : E →ₗ[F] E')
    {P : Submodule F E} {Q : Submodule F E'} (hm : ∀ x ∈ P, f x ∈ Q)
    (hi : ∀ x ∈ P, f x = 0 → x = 0) : finrank F P ≤ finrank F Q :=
  LinearMap.finrank_le_finrank_of_injective (f := f.restrict hm) <| by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx ↦ Subtype.ext (hi x x.property (congrArg Subtype.val hx))

omit [FiniteDimensional F V] in
private theorem eq_zero_of_vanish {Z : Submodule F V} {y : V} (hZ : Z ⊔ F ∙ y = ⊤)
    {M : End F V} (h : ∀ z ∈ Z, M z = 0) (hy : M y = 0) : M = 0 := by
  have : Z ⊔ F ∙ y ≤ LinearMap.ker M :=
    sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
  rw [hZ] at this
  exact LinearMap.ext fun x ↦ this Submodule.mem_top

private theorem finrank_sup_span {Z : Submodule F V} {y : V} (hy : y ∉ Z) :
    finrank F Z + 1 ≤ finrank F ↥(Z ⊔ F ∙ y) :=
  Submodule.finrank_lt_finrank_of_lt <| lt_of_le_of_ne le_sup_left fun h ↦
    hy (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))

private theorem sup_span_eq_top {Z : Submodule F V} {y : V} (hy : y ∉ Z)
    (hZ : finrank F V ≤ finrank F Z + 1) : Z ⊔ F ∙ y = ⊤ :=
  Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (hZ.trans (finrank_sup_span hy)))

variable {S : Submodule F (End F V)}

omit [FiniteDimensional F V] in
private theorem pow_no_ker (hR : ∀ x : V, (∀ M ∈ S, M x = 0) → x = 0) :
    ∀ (n : ℕ) (x : V), (∀ M ∈ S ^ n, M x = 0) → x = 0
  | 0, x, h => h 1 (by rw [pow_zero]; exact Submodule.one_le.mp le_rfl)
  | n + 1, x, h => hR x fun M hM ↦ pow_no_ker hR n _ fun N hN ↦
      h (N * M) (by rw [pow_succ]; exact Submodule.mul_mem_mul hN hM)

omit [FiniteDimensional F V] in
private theorem pow_range (hL : ∀ Z : Submodule F V, Z ≠ ⊤ → ∃ M ∈ S, ∃ x, M x ∉ Z) :
    ∀ (n : ℕ) (Z : Submodule F V), Z ≠ ⊤ → ∃ M ∈ S ^ n, ∃ x, M x ∉ Z
  | 0, Z, hZ => by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ Z := by simpa [Submodule.eq_top_iff'] using hZ
    exact ⟨1, by rw [pow_zero]; exact Submodule.one_le.mp le_rfl, x, hx⟩
  | n + 1, Z, hZ => by
    obtain ⟨N, hN, y, hy⟩ := pow_range hL n Z hZ
    obtain ⟨M, hM, x, hx⟩ := hL (Z.comap N) fun h ↦
      hy (show y ∈ Z.comap N from h ▸ Submodule.mem_top)
    exact ⟨N * M, by rw [pow_succ]; exact Submodule.mul_mem_mul hN hM, x, hx⟩

/-- On `U`, the elements of `S` realise all functionals times `ℓ`. -/
private theorem exists_mem_functional {U : Submodule F V} {ℓ : V}
    (hR : ∀ x : V, (∀ M ∈ S, M x = 0) → x = 0)
    (hSU : ∀ M ∈ S, ∀ u ∈ U, M u ∈ F ∙ ℓ) (hℓ : ℓ ≠ 0) (φ : Dual F U) :
    ∃ M ∈ S, ∀ u : U, M u = φ u • ℓ := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F hℓ
  have hform (M : End F V) (hM : M ∈ S) (u : U) : M u = f (M u) • ℓ := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hSU M hM u u.property)
    rw [← hc, map_smul, hf, smul_eq_mul, mul_one]
  let g : End F V →ₗ[F] Dual F U :=
    { toFun := fun M ↦ f ∘ₗ M ∘ₗ U.subtype
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hW : S.map g = ⊤ := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (S.map g)
    have h0 : (S.map g).dualCoannihilator = ⊥ := (Submodule.eq_bot_iff _).mpr fun u hu ↦
      Subtype.ext <| hR u fun M hM ↦ by
        have : f (M u) = 0 :=
          (Submodule.mem_dualCoannihilator _).mp hu (g M) (Submodule.mem_map_of_mem hM)
        rw [hform M hM u, this, zero_smul]
    rw [h0, finrank_bot, add_zero, ← Subspace.dual_finrank_eq (K := F) (V := U)] at h
    exact Submodule.eq_top_of_finrank_eq h
  obtain ⟨M, hM, hMφ⟩ : φ ∈ S.map g := hW ▸ Submodule.mem_top
  exact ⟨M, hM, fun u ↦ by rw [hform M hM u, ← hMφ]; rfl⟩

/-- A space of maps `U → V` containing `φ ⊗ w` for all functionals `φ` and all `w ∈ X` has
dimension at least `dim U * dim X`. -/
private theorem mul_finrank_le {U X : Submodule F V} {P : Submodule F (U →ₗ[F] V)}
    (h : ∀ w ∈ X, ∀ φ : Dual F U, φ.smulRight w ∈ P) :
    finrank F U * finrank F X ≤ finrank F P := by
  rw [← Module.finrank_linearMap F F U X]
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.compRight F X.subtype).codRestrict P fun f ↦ ?_) fun f g hfg ↦ ?_
  · let b := Module.finBasis F U
    have : X.subtype ∘ₗ f = ∑ i, (b.coord i).smulRight (f (b i) : V) := by
      refine b.ext fun j ↦ ?_
      simp [LinearMap.sum_apply, Finsupp.single_apply]
    change X.subtype ∘ₗ f ∈ P
    rw [this]
    exact Submodule.sum_mem _ fun i _ ↦ h _ (f (b i)).property _
  · ext u
    exact LinearMap.congr_fun (congrArg Subtype.val hfg) u

/-- The dimension estimate. Here `T` and `Y` stand for `Sⁿ` and `Sⁿ⁻¹ ℓ`, and `Q` contains
`T K` and `K T`. -/
private theorem finrank_le_of_line {T K Q : Submodule F (End F V)} {U Y : Submodule F V} {ℓ : V}
    (ha : 2 ≤ finrank F U) (hd : finrank F V ≤ finrank F U + 2) (hℓU : ℓ ∉ U)
    (hK : ∀ M ∈ K, ∀ u ∈ U, M u ∈ F ∙ ℓ)
    (hTU : ∀ M ∈ T, ∀ u ∈ U, M u ∈ Y)
    (hT : ∀ y ∈ Y, ∀ φ : Dual F U, ∃ M ∈ T, ∀ u : U, M u = φ u • y)
    (hker : ∀ x : V, (∀ M ∈ T, M x = 0) → x = 0)
    (hran : ∀ Z : Submodule F V, Z ≠ ⊤ → ∃ M ∈ T, ∃ x, M x ∉ Z)
    (hTℓ : Y ≤ U → ∀ M ∈ T, M ℓ ∈ F ∙ ℓ)
    (hTK : ∀ N ∈ T, ∀ M ∈ K, N * M ∈ Q) (hKT : ∀ M ∈ K, ∀ N ∈ T, M * N ∈ Q) :
    finrank F K ≤ finrank F Q := by
  have hℓ : ℓ ≠ 0 := fun h ↦ hℓU (h ▸ U.zero_mem)
  let r : End F V →ₗ[F] (U →ₗ[F] V) := LinearMap.lcomp F V U.subtype
  have hr (M : End F V) : r M = 0 ↔ ∀ u ∈ U, M u = 0 :=
    ⟨fun h u hu ↦ LinearMap.congr_fun h ⟨u, hu⟩, fun h ↦ LinearMap.ext fun u ↦ h u u.property⟩
  let e (y : V) : End F V →ₗ[F] V := LinearMap.applyₗ y
  -- The three layers: restriction to `U`, value at `y`, and the rest.
  have hsplit (P : Submodule F (End F V)) (y : V) :
      finrank F P = finrank F (P.map r) + (finrank F ((P ⊓ LinearMap.ker r).map (e y)) +
        finrank F ↥(P ⊓ LinearMap.ker r ⊓ LinearMap.ker (e y))) := by
    rw [Submodule.finrank_map_add_finrank_inf_ker, Submodule.finrank_map_add_finrank_inf_ker]
  have hφa : finrank F (K.map r) ≤ finrank F U := by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F hℓ
    rw [← Subspace.dual_finrank_eq (K := F) (V := U), ← finrank_top F (Dual F U)]
    refine finrank_le_of_injOn (LinearMap.compRight F f) (fun _ _ ↦ Submodule.mem_top) ?_
    rintro _ ⟨M, hM, rfl⟩ h
    refine (hr M).mpr fun u hu ↦ ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hK M hM u hu)
    have h0 : f (M u) = 0 := LinearMap.congr_fun h ⟨u, hu⟩
    rw [← hc, map_smul, hf, smul_eq_mul, mul_one] at h0
    rw [← hc, h0, zero_smul]
  have hφ : finrank F (K.map r) ≤ finrank F (Q.map r) := by
    obtain ⟨N, hN, hNℓ⟩ : ∃ N ∈ T, N ℓ ≠ 0 := by
      by_contra! h; exact hℓ (hker ℓ h)
    refine finrank_le_of_injOn (LinearMap.compRight F N) ?_ ?_
    · rintro _ ⟨M, hM, rfl⟩
      exact ⟨N * M, hTK N hN M hM, rfl⟩
    · rintro _ ⟨M, hM, rfl⟩ h
      refine (hr M).mpr fun u hu ↦ ?_
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hK M hM u hu)
      have h0 : N (M u) = 0 := LinearMap.congr_fun h ⟨u, hu⟩
      rw [← hc, map_smul] at h0
      rw [← hc, (smul_eq_zero.mp h0).resolve_right hNℓ, zero_smul]
  have hTKU {N M : End F V} (hN : N ∈ T) (hM : M ∈ K ⊓ LinearMap.ker r) :
      N * M ∈ Q ⊓ LinearMap.ker r :=
    ⟨hTK N hN M hM.1, (hr _).mpr fun u hu ↦ by
      rw [mul_apply_eq_comp, (hr M).mp hM.2 u hu, map_zero]⟩
  -- Left multiplication keeps each of the two lower layers nonzero.
  have hq (y : V) (h : finrank F ((K ⊓ LinearMap.ker r).map (e y)) ≠ 0) :
      1 ≤ finrank F ((Q ⊓ LinearMap.ker r).map (e y)) := by
    obtain ⟨_, ⟨M, hM, rfl⟩, hMy⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.finrank_eq_zero.mpr h)
    obtain ⟨N, hN, hNy⟩ : ∃ N ∈ T, N (M y) ≠ 0 := by
      by_contra! h; exact hMy (hker _ h)
    exact Submodule.one_le_finrank_iff.mpr fun h0 ↦ hNy <| (Submodule.eq_bot_iff _).mp h0 _
      ⟨N * M, hTKU hN hM, rfl⟩
  have hq₁ (y : V) (h : finrank F ↥(K ⊓ LinearMap.ker r ⊓ LinearMap.ker (e y)) ≠ 0) :
      1 ≤ finrank F ↥(Q ⊓ LinearMap.ker r ⊓ LinearMap.ker (e y)) := by
    obtain ⟨M, hM, hM0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.finrank_eq_zero.mpr h)
    obtain ⟨x, hx⟩ : ∃ x, M x ≠ 0 := by
      by_contra! h; exact hM0 (LinearMap.ext h)
    obtain ⟨N, hN, hNx⟩ : ∃ N ∈ T, N (M x) ≠ 0 := by
      by_contra! h; exact hx (hker _ h)
    refine Submodule.one_le_finrank_iff.mpr fun h0 ↦ hNx <|
      LinearMap.congr_fun ((Submodule.eq_bot_iff _).mp h0 (N * M) ⟨hTKU hN hM.1, ?_⟩) x
    change N (M y) = 0
    rw [show M y = 0 from hM.2, map_zero]
  -- Right multiplication by elements of `T` that are `φ ⊗ y` on `U`.
  have hX {X : Submodule F V} (h : ∀ w ∈ X, ∃ M₁ ∈ K, ∃ M₂ ∈ K, ∃ y₁ ∈ Y, ∃ y₂ ∈ Y,
      M₁ y₁ + M₂ y₂ = w) : finrank F U * finrank F X ≤ finrank F (Q.map r) := by
    refine mul_finrank_le fun w hw φ ↦ ?_
    obtain ⟨M₁, h₁, M₂, h₂, y₁, hy₁, y₂, hy₂, rfl⟩ := h w hw
    obtain ⟨N₁, hN₁, h₁'⟩ := hT y₁ hy₁ φ
    obtain ⟨N₂, hN₂, h₂'⟩ := hT y₂ hy₂ φ
    refine ⟨M₁ * N₁ + M₂ * N₂, Q.add_mem (hKT _ h₁ _ hN₁) (hKT _ h₂ _ hN₂), ?_⟩
    ext u
    change M₁ (N₁ u) + M₂ (N₂ u) = φ u • (M₁ y₁ + M₂ y₂)
    rw [h₁', h₂', map_smul, map_smul, smul_add]
  -- If `Y ⊆ U + ⟨y⟩`, the last layer survives right multiplication in one of the two layers.
  have hlast {y : V} (hyU : y ∉ U) (hY : Y ≤ U ⊔ F ∙ y) :
      finrank F ↥(K ⊓ LinearMap.ker r ⊓ LinearMap.ker (e y)) ≤
        finrank F ((Q ⊓ LinearMap.ker r).map (e y)) ∧ (∃ N ∈ T, N y ∉ U ⊔ F ∙ y) ∨
      finrank F ↥(K ⊓ LinearMap.ker r ⊓ LinearMap.ker (e y)) ≤
        finrank F ↥(Q ⊓ LinearMap.ker r ⊓ LinearMap.ker (e y)) := by
    have hdim : finrank F V ≤ finrank F ↥(U ⊔ F ∙ y) + 1 := by
      have := finrank_sup_span hyU; omega
    have hvan {M : End F V} (hM : M ∈ K ⊓ LinearMap.ker r ⊓ LinearMap.ker (e y)) :
        ∀ z ∈ U ⊔ F ∙ y, M z = 0 := by
      have : U ⊔ F ∙ y ≤ LinearMap.ker M :=
        sup_le ((hr M).mp hM.1.2) ((Submodule.span_singleton_le_iff_mem _ _).mpr hM.2)
      exact this
    have hmem {M N : End F V} (hM : M ∈ K ⊓ LinearMap.ker r ⊓ LinearMap.ker (e y))
        (hN : N ∈ T) : M * N ∈ Q ⊓ LinearMap.ker r :=
      ⟨hKT M hM.1.1 N hN, (hr _).mpr fun u hu ↦ hvan hM _ (hY (hTU N hN u hu))⟩
    by_cases hy : ∃ N ∈ T, N y ∉ U ⊔ F ∙ y
    · obtain ⟨N, hN, hNy⟩ := hy
      refine Or.inl ⟨finrank_le_of_injOn (e (N y)) (fun M hM ↦ ⟨M * N, hmem hM hN, rfl⟩)
        fun M hM h ↦ eq_zero_of_vanish (sup_span_eq_top hNy hdim) (hvan hM) h, N, hN, hNy⟩
    · push Not at hy
      refine Or.inr ?_
      by_cases hZ : U ⊔ F ∙ y = ⊤
      · have : K ⊓ LinearMap.ker r ⊓ LinearMap.ker (e y) = ⊥ :=
          (Submodule.eq_bot_iff _).mpr fun M hM ↦
            LinearMap.ext fun x ↦ hvan hM x (hZ ▸ Submodule.mem_top)
        rw [this, finrank_bot]; exact Nat.zero_le _
      obtain ⟨N, hN, x, hx⟩ := hran _ hZ
      refine finrank_le_of_injOn (LinearMap.mulRight F N)
        (fun M hM ↦ ⟨hmem hM hN, hvan hM _ (hy N hN)⟩) fun M hM h ↦
          eq_zero_of_vanish (sup_span_eq_top hx hdim) (hvan hM) (LinearMap.congr_fun h x)
  by_cases hYU : Y ≤ U
  · -- `T` preserves `U` and `U + ⟨ℓ⟩`.
    have h₁ : finrank F ((K ⊓ LinearMap.ker r).map (e ℓ)) ≤
        finrank F ((Q ⊓ LinearMap.ker r).map (e ℓ)) := by
      obtain ⟨N, hN, hNℓ⟩ : ∃ N ∈ T, N ℓ ≠ 0 := by
        by_contra! h; exact hℓ (hker ℓ h)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hTℓ hYU N hN)
      have hc0 : c ≠ 0 := by rintro rfl; exact hNℓ (by rw [← hc, zero_smul])
      refine Submodule.finrank_mono ?_
      rintro _ ⟨M, hM, rfl⟩
      refine (Submodule.smul_mem_iff _ hc0).mp ⟨M * N, ⟨hKT M hM.1 N hN, (hr _).mpr fun u hu ↦
        (hr M).mp hM.2 _ (hYU (hTU N hN u hu))⟩, ?_⟩
      change M (N ℓ) = c • M ℓ
      rw [← hc, map_smul]
    have h₂ := (hlast hℓU (hYU.trans le_sup_left)).resolve_left fun ⟨_, N, hN, h⟩ ↦
      h (Submodule.mem_sup_right (hTℓ hYU N hN))
    rw [hsplit K ℓ, hsplit Q ℓ]
    omega
  obtain ⟨y, hyY, hyU⟩ := Set.not_subset.mp hYU
  rw [hsplit K y, hsplit Q y]
  have h₁ := hq y
  have h₂ := hq₁ y
  have hle : (K ⊓ LinearMap.ker r).map (e y) ≤ K.map (e y) := Submodule.map_mono inf_le_left
  by_cases hY : Y ≤ U ⊔ F ∙ y
  · have h₃ : finrank F U * finrank F ((K ⊓ LinearMap.ker r).map (e y)) ≤
        finrank F (Q.map r) := hX fun w hw ↦ by
      obtain ⟨M, hM, rfl⟩ := hw
      exact ⟨M, hM.1, 0, K.zero_mem, y, hyY, y, hyY, by simp [e]⟩
    have h₄ := hlast hyU hY
    generalize finrank F ((K ⊓ LinearMap.ker r).map (e y)) = x at *
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rcases h₄ with h₄ | h₄ <;> omega
    · have : finrank F U + x ≤ finrank F U * x + 1 := by
        obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' hx
        nlinarith [Nat.zero_le (x * (finrank F U - 2)), Nat.mul_le_mul_right x ha]
      rcases h₄ with h₄ | h₄ <;> omega
  · obtain ⟨z, hzY, hz⟩ := Set.not_subset.mp hY
    have hdim : finrank F V ≤ finrank F ↥(U ⊔ F ∙ y) + 1 := by
      have := finrank_sup_span hyU; omega
    have h₃ : finrank F U * finrank F ↥(K.map (e y) ⊔ K.map (e z)) ≤ finrank F (Q.map r) :=
      hX fun w hw ↦ by
        obtain ⟨_, ⟨M₁, h₁, rfl⟩, _, ⟨M₂, h₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
        exact ⟨M₁, h₁, M₂, h₂, y, hyY, z, hzY, rfl⟩
    have h₄ := Submodule.finrank_mono (hle.trans (le_sup_left (b := K.map (e z))))
    have h₅ : finrank F ↥(K ⊓ LinearMap.ker r ⊓ LinearMap.ker (e y)) ≤
        finrank F ↥(K.map (e y) ⊔ K.map (e z)) :=
      finrank_le_of_injOn (e z)
        (fun M hM ↦ Submodule.mem_sup_right (Submodule.mem_map_of_mem hM.1.1)) fun M hM h ↦ by
          refine eq_zero_of_vanish (sup_span_eq_top hz hdim) (fun v hv ↦ ?_) h
          have : U ⊔ F ∙ y ≤ LinearMap.ker M :=
            sup_le ((hr M).mp hM.1.2) ((Submodule.span_singleton_le_iff_mem _ _).mpr hM.2)
          exact this hv
    generalize finrank F ↥(K.map (e y) ⊔ K.map (e z)) = m at *
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · omega
    · have : finrank F U + 2 * m ≤ finrank F U * m + 2 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
        nlinarith [Nat.mul_le_mul_right m ha]
      omega

end Core

/-- Let `S ⊆ M_d(ℂ)` be irreducible and let `V ⊊ ℂ^d` have dimension at least `2` and
codimension at most `2`. If `S` sends `V` into a line, then `S` has symmetric word expansion.

For `2 ≤ dim V` the bound on the codimension cannot be relaxed, except possibly for `dim V = 2` and
`d = 5`; see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem hasWordExpansion_of_compressed_line {d : ℕ} (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ U : Submodule ℂ (Fin d → ℂ), (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (V W : Submodule ℂ (Fin d → ℂ)) (hV : 2 ≤ finrank ℂ V) (hVd : finrank ℂ V < d)
    (hd : d ≤ finrank ℂ V + 2) (hW : finrank ℂ W = 1)
    (hComp : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) : HasWordExpansion S := by
  intro p hp K hKS
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rcases n with _ | m
  · exact Submodule.finrank_mono (by simp [wordExpand])
  obtain ⟨ℓ, hℓW, hℓ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.finrank_eq_zero.mpr (by omega : finrank ℂ W ≠ 0))
  have hWℓ : W = ℂ ∙ ℓ := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hℓW)
    (by rw [finrank_span_singleton hℓ, hW])).symm
  let c : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] End ℂ (Fin d → ℂ) := Matrix.toLinAlgEquiv'
  have hc (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) : c M v = M *ᵥ v := rfl
  let m' (P : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := P.map c.toAlgHom.toLinearMap
  have hfin (P : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) : finrank ℂ (m' P) = finrank ℂ P :=
    LinearEquiv.finrank_map_eq c.toLinearEquiv P
  have hS {M : End ℂ (Fin d → ℂ)} (hM : M ∈ m' S) {v : Fin d → ℂ} (hv : v ∈ V) :
      M v ∈ ℂ ∙ ℓ := by
    obtain ⟨N, hN, rfl⟩ := hM
    exact hWℓ ▸ hComp N hN v hv
  have hR : ∀ x, (∀ M ∈ m' S, M x = 0) → x = 0 := fun x hx ↦
    no_right_ker_of_irreducible (by omega) hIrr x fun M hM ↦
      hx (c M) (Submodule.mem_map_of_mem hM)
  have hran : ∀ Z : Submodule ℂ (Fin d → ℂ), Z ≠ ⊤ → ∃ M ∈ m' S, ∃ x, M x ∉ Z := by
    intro Z hZ
    by_contra! h
    have hZ0 := (hIrr Z fun M hM v _ ↦ h _ (Submodule.mem_map_of_mem hM) v).resolve_right hZ
    subst hZ0
    exact hℓ (hR ℓ fun M hM ↦ (Submodule.mem_bot ℂ).mp (h M hM ℓ))
  have hℓV : ℓ ∉ V := fun h ↦ by
    rcases hIrr V fun M hM v hv ↦ (hWℓ.le.trans
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h)) (hComp M hM v hv) with h0 | h0
    · rw [h0, finrank_bot] at hV; omega
    · rw [h0, finrank_top, Module.finrank_fin_fun] at hVd; omega
  have key := finrank_le_of_line (T := m' S ^ (m + 1)) (K := m' K)
    (Q := m' S ^ (m + 1) * m' K ⊔ m' K * m' S ^ (m + 1)) (U := V) (ℓ := ℓ)
    (Y := (m' S ^ m).map (LinearMap.applyₗ ℓ)) hV (by simpa using hd) hℓV
    (fun M hM u hu ↦ hS (Submodule.map_mono hKS hM) hu)
    (fun M hM u hu ↦ ?_) ?_ (pow_no_ker hR _) (pow_range hran _) ?_
    (fun N hN M hM ↦ Submodule.mem_sup_left (Submodule.mul_mem_mul hN hM))
    (fun M hM N hN ↦ Submodule.mem_sup_right (Submodule.mul_mem_mul hM hN))
  · rw [hfin] at key
    refine key.trans ?_
    have : m' S ^ (m + 1) * m' K ⊔ m' K * m' S ^ (m + 1) =
        m' (S ^ (m + 1) * K ⊔ K * S ^ (m + 1)) := by
      simp only [m', Submodule.map_sup, Submodule.map_mul, Submodule.map_pow]
    rw [this, hfin]
    refine Submodule.finrank_mono (sup_le ?_ ?_)
    · refine le_trans ?_ (le_iSup _ (⟨m + 1, by omega⟩ : Fin (m + 1 + 1)))
      simp
    · refine le_trans ?_ (le_iSup _ (⟨0, by omega⟩ : Fin (m + 1 + 1)))
      simp
  · rw [pow_succ] at hM
    induction hM using Submodule.mul_induction_on' with
    | mem_mul_mem N hN M hM =>
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hS hM hu)
      rw [mul_apply_eq_comp, ← ha, map_smul]
      exact Submodule.smul_mem _ _ ⟨N, hN, rfl⟩
    | add x _ y _ hx hy => exact Submodule.add_mem _ hx hy
  · rintro _ ⟨N, hN, rfl⟩ φ
    obtain ⟨M, hM, h⟩ := exists_mem_functional hR (fun M hM u hu ↦ hS hM hu) hℓ φ
    refine ⟨N * M, by rw [pow_succ]; exact Submodule.mul_mem_mul hN hM, fun u ↦ ?_⟩
    rw [mul_apply_eq_comp, h, map_smul]
    rfl
  · intro hYV M hM
    rw [pow_succ'] at hM
    induction hM using Submodule.mul_induction_on' with
    | mem_mul_mem N hN M hM => exact hS hN (hYV ⟨M, hM, rfl⟩)
    | add x _ y _ hx hy => exact Submodule.add_mem _ hx hy

/-- Every irreducible `(d - 1, 1)`-compressed subspace (`d ≥ 3`) satisfies `HasWordExpansion`. -/
theorem hasWordExpansion_of_compressed_pred_one {d : ℕ} (hd : 3 ≤ d)
    (S₀ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ M ∈ S₀, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (V W : Submodule ℂ (Fin d → ℂ)) (hV : finrank ℂ V = d - 1) (hW : finrank ℂ W = 1)
    (hComp : ∀ M ∈ S₀, ∀ v ∈ V, M *ᵥ v ∈ W) :
    HasWordExpansion S₀ :=
  hasWordExpansion_of_compressed_line S₀ hIrr V W (by omega) (by omega) (by omega) hW hComp

end Matrix
