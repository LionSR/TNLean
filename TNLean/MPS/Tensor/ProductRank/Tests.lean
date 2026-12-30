/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.ProductRank.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Separating product terms on a small set of sites

On normalized product vectors a partial coefficient is obtained by testing a
subset of the sites. The space of all such tests, evaluated on \(r\) product
terms, has dimension at most \(r\). Whenever it can grow, adding a single
site can make it grow. The empty product already contributes one dimension when
there is a term, so \(r-1\) sites suffice.
-/

@[expose] public section

noncomputable section

namespace MPSTensor.ProductRank

variable {d N K : ℕ} {I : Type}
open Module Submodule

/-- A collection of single-site vectors, one at each site. -/
abbrev Factors (N d : ℕ) := Fin N → Fin d → ℂ

/-- A partial coefficient. Missing sites carry the common normalizing covector. -/
def monomial (S : Finset (Fin N)) (σ : Fin N → Fin d) (x : Factors N d) : ℂ :=
  ∏ t ∈ S, x t (σ t)

/-- Linear combinations of tests involving only sites of \(S\). -/
def tests (d : ℕ) (S : Finset (Fin N)) : Submodule ℂ (Factors N d → ℂ) :=
  span ℂ {g | ∃ T ⊆ S, ∃ σ, g = monomial T σ}

/-- Evaluate a test on each member of a product decomposition. -/
def restrict (v : I → Factors N d) : (Factors N d → ℂ) →ₗ[ℂ] (I → ℂ) :=
  LinearMap.funLeft ℂ ℂ v

/-- The accessible coefficients on the term index. -/
def readings (v : I → Factors N d) (S : Finset (Fin N)) := (tests d S).map (restrict v)

variable {S T U : Finset (Fin N)} {v : I → Factors N d} {g h : Factors N d → ℂ}

theorem tests_mono (h : S ⊆ T) : tests d S ≤ tests d T := by
  refine span_mono ?_
  rintro _ ⟨A, hA, σ, rfl⟩
  exact ⟨A, hA.trans h, σ, rfl⟩

theorem readings_mono (v : I → Factors N d) (h : S ⊆ T) : readings v S ≤ readings v T :=
  map_mono (tests_mono h)

theorem monomial_mem (S : Finset (Fin N)) (σ : Fin N → Fin d) :
    monomial S σ ∈ tests d S :=
  subset_span ⟨S, le_rfl, σ, rfl⟩

theorem coordinate_mem {t : Fin N} (ht : t ∈ S) (a : Fin d) :
    (fun x : Factors N d ↦ x t a) ∈ tests d S := by
  have := tests_mono (Finset.singleton_subset_iff.mpr ht) (monomial_mem {t} (fun _ ↦ a))
  have he : monomial {t} (fun _ ↦ a) = fun x ↦ x t a := by funext; simp [monomial]
  rwa [he] at this

theorem tests_mul (hg : g ∈ tests d S) (hh : h ∈ tests d T) (hd : Disjoint S T) :
    g * h ∈ tests d (S ∪ T) := by
  induction hg using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  | mem g hg =>
    obtain ⟨A, hA, σ, rfl⟩ := hg
    induction hh using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
    | mem h hh =>
      obtain ⟨B, hB, τ, rfl⟩ := hh
      have hab := Disjoint.mono hA hB hd
      refine subset_span ⟨A ∪ B, Finset.union_subset_union hA hB,
        fun i ↦ if i ∈ A then σ i else τ i, ?_⟩
      funext x
      rw [Pi.mul_apply, monomial, monomial, monomial, Finset.prod_union hab]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun t ht ↦ ?_)
        (Finset.prod_congr rfl fun t ht ↦ ?_)
      · rw [ite_eq_left ht]
      · rw [ite_eq_right (Finset.disjoint_right.mp hab ht)]

theorem tests_congr (hg : g ∈ tests d S) {x y : Factors N d}
    (he : ∀ t ∈ S, x t = y t) : g x = g y := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨A, hA, σ, rfl⟩ := hg
    exact Finset.prod_congr rfl fun t ht ↦ by rw [he t (hA ht)]
  | zero => rfl
  | add _ _ _ _ hx hy => simp [hx, hy]
  | smul c _ _ hx => simp [hx]

theorem readings_congr (hr : readings v U ≤ readings v S) (hg : g ∈ tests d U)
    {i j : I} (he : ∀ t ∈ S, v i t = v j t) : g (v i) = g (v j) := by
  obtain ⟨f, hf, hfe⟩ := hr (mem_map_of_mem hg)
  exact (congrFun hfe i).symm.trans ((tests_congr hf he).trans (congrFun hfe j))

private theorem span_of_no_growth
    (he : ∀ t ∈ U, readings v (insert t S) ≤ readings v S) :
    readings v U ≤ readings v S := by
  rw [readings, map_le_iff_le_comap]
  refine span_le.mpr ?_
  rintro _ ⟨T, hT, σ, rfl⟩
  rw [SetLike.mem_coe, mem_comap]
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hs : T ⊆ S
    · exact mem_map_of_mem (tests_mono hs (monomial_mem T σ))
    obtain ⟨t, ht, hts⟩ := Finset.not_subset.mp hs
    obtain ⟨f, hf, hfe⟩ := ih (T.erase t) (Finset.erase_ssubset ht)
      ((Finset.erase_subset _ _).trans hT)
    refine he t (hT ht) ⟨(fun x ↦ x t (σ t)) * f, ?_, ?_⟩
    · rw [SetLike.mem_coe]
      simpa only [Finset.singleton_union] using
        tests_mul (coordinate_mem (Finset.mem_singleton_self t) (σ t)) hf
          (Finset.disjoint_singleton_left.mpr hts)
    · funext i
      change v i t (σ t) * f (v i) = _
      have hfi : f (v i) = monomial (T.erase t) σ (v i) := congrFun hfe i
      rw [hfi]
      exact Finset.mul_prod_erase T (fun t ↦ v i t (σ t)) ht

/-- Keep only sites that strictly increase the dimension. The constant
test already contributes one dimension for a nonempty family. -/
theorem exists_small_readings [Fintype I] (v : I → Factors N d) (U : Finset (Fin N)) :
    ∃ S ⊆ U, S.card ≤ Fintype.card I - 1 ∧ readings v U ≤ readings v S := by
  classical
  let P := U.powerset.filter (fun S ↦ S.card ≤ finrank ℂ (readings v S) - 1)
  have hp : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨S, hS, hmax⟩ := P.exists_max_image Finset.card hp
  simp only [P, Finset.mem_filter, Finset.mem_powerset] at hS hmax
  have hb := hS.2.trans (Nat.sub_le_sub_right (Submodule.finrank_le (readings v S)) 1)
  rw [finrank_pi] at hb
  refine ⟨S, hS.1, hb, span_of_no_growth fun t ht ↦ ?_⟩
  by_cases hts : t ∈ S
  · rw [Finset.insert_eq_of_mem hts]
  by_contra hn
  have hs := finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (readings_mono v (Finset.subset_insert t S)) hn)
  have hpos : 0 < finrank ℂ (readings v S) := by
    apply Nat.pos_of_ne_zero
    intro hz
    apply hn
    rw [Submodule.finrank_eq_zero.mp hz, readings, Submodule.map_le_iff_le_comap,
      tests, Submodule.span_le]
    rintro _ ⟨T, _, σ, rfl⟩
    apply (Submodule.mem_bot ℂ).mpr
    funext i
    have hmem : restrict v (monomial ∅ σ) ∈ readings v S :=
      Submodule.mem_map_of_mem (tests_mono (Finset.empty_subset _) (monomial_mem _ _))
    rw [Submodule.finrank_eq_zero.mp hz, Submodule.mem_bot] at hmem
    have h0 : monomial ∅ σ (v i) = 0 := congrFun hmem i
    simp [monomial] at h0
  have hcard : (insert t S).card = S.card + 1 := Finset.card_insert_of_notMem hts
  have := hmax (insert t S) ⟨Finset.insert_subset ht hS.1, by omega⟩
  omega

end MPSTensor.ProductRank
