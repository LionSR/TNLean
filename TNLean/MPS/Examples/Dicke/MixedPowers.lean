/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.PowerBasis
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Mixed powers in a periodic matrix product

Suppose the trace of \(X^k Y^{N-k}\) is a polynomial of degree at most \(r\) in \(k\).
On the virtual matrix space let \(T\) be left multiplication by \(X\) minus right
multiplication by \(Y\). The successive differences are the traces with powers of \(T\)
inserted. Once \(N-r\) reaches the dimension of this space, only the generalized
zero eigenspace of \(T\) contributes. It pairs equal eigenvalues of \(X\) and \(Y\).
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.Dicke

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private lemma primary_isCompl (T : End ℂ V) (a : ℂ) :
    IsCompl (T.maxGenEigenspace a) (⨆ b, ⨆ _ : b ≠ a, T.maxGenEigenspace b) := by
  refine ⟨T.independent_maxGenEigenspace a, codisjoint_iff_le_sup.mpr ?_⟩
  rw [← T.iSup_maxGenEigenspace_eq_top]
  refine iSup_le fun b ↦ ?_
  by_cases h : b = a
  · exact h ▸ le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le b h le_rfl)

/-- Projection onto the generalized \(a\)-eigenspace along all other primary spaces. -/
private def primary (T : End ℂ V) (a : ℂ) : End ℂ V :=
  Submodule.projection _ _ (primary_isCompl T a)

private lemma primary_mem (T : End ℂ V) (a : ℂ) (x : V) :
    primary T a x ∈ T.maxGenEigenspace a :=
  Submodule.projection_apply_mem (primary_isCompl T a) x

private lemma primary_apply (T : End ℂ V) (a : ℂ) {b : ℂ} {x : V}
    (hx : x ∈ T.maxGenEigenspace b) :
    primary T a x = if b = a then x else 0 := by
  split_ifs with h
  · subst b
    exact Submodule.projection_apply_of_mem_left (primary_isCompl T a) hx
  · exact (Submodule.projection_apply_eq_zero_iff (primary_isCompl T a)).mpr
      (Submodule.mem_iSup_of_mem b <| Submodule.mem_iSup_of_mem h hx)

private lemma primary_commute {T S : End ℂ V} (h : Commute T S) (a : ℂ) :
    Commute (primary T a) S := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : x ∈ ⨆ b, T.maxGenEigenspace b := T.iSup_maxGenEigenspace_eq_top.symm ▸
    Submodule.mem_top
  refine Submodule.iSup_induction T.maxGenEigenspace (motive := fun y ↦
    (primary T a * S) y = (S * primary T a) y) hx ?_ (by simp) ?_
  · intro b x hx
    rw [mul_apply_eq_comp, mul_apply_eq_comp, primary_apply _ _ hx,
      primary_apply _ _ (End.mapsTo_maxGenEigenspace_of_comm h b hx)]
    split <;> simp
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

private lemma vanish_of_initial (S : End ℂ V) (v : V) (f : V →ₗ[ℂ] ℂ)
    (h : ∀ i < finrank ℂ V, f ((S ^ i) v) = 0) (n : ℕ) : f ((S ^ n) v) = 0 := by
  have hd := Polynomial.natDegree_le_of_dvd S.minpoly_dvd_charpoly S.charpoly_monic.ne_zero
  rw [S.charpoly_natDegree] at hd
  have hmem := (LinearMap.isIntegral S).mem_span_pow (y := S ^ n) ⟨Polynomial.X ^ n, by simp⟩
  have hle : Submodule.span ℂ (Set.range fun i : Fin (minpoly ℂ S).natDegree ↦ S ^ (i : ℕ)) ≤
      ker (f ∘ₗ (LinearMap.applyₗ v : End ℂ V →ₗ[ℂ] V)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact h i (i.isLt.trans_le hd)
  exact hle hmem

private lemma pow_zero_on_primary (T : End ℂ V) {x : V} (hx : x ∈ T.maxGenEigenspace 0)
    {m : ℕ} (hm : finrank ℂ (T.maxGenEigenspace 0) ≤ m) : (T ^ m) x = 0 := by
  let E := T.maxGenEigenspace 0
  have he : ∀ y ∈ E, T y ∈ E :=
    fun _ hy ↦ End.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) 0 hy
  obtain ⟨k, hk⟩ := End.mem_genEigenspace_top.mp hx
  simp only [zero_smul, sub_zero, mem_ker] at hk
  have hv : (⟨x, hx⟩ : E) ∈ ker ((T.restrict he) ^ k) := by
    rw [End.pow_restrict, mem_ker]
    exact Subtype.ext hk
  have h := End.ker_pow_le_ker_pow_finrank (T.restrict he) k hv
  rw [← End.ker_pow_eq_ker_pow_finrank_of_le hm, End.pow_restrict, mem_ker] at h
  exact congrArg Subtype.val h

private lemma primary_invariant {T S : End ℂ V} (h : Commute T S) (a : ℂ) :
    ∀ y ∈ ker (primary T a), S y ∈ ker (primary T a) := by
  intro y hy
  rw [mem_ker, ← mul_apply_eq_comp, (primary_commute h a).eq, mul_apply_eq_comp,
    mem_ker.mp hy, map_zero]

/-- On the complement of the generalized kernel, \(T\) is invertible. There the moments
\(S^j T^{N-j}\) are iterates of \(T^{-1} S\) applied to \(T^N\). -/
private lemma vanish_on_complement {T S : End ℂ V} (h : Commute T S) (x : V)
    (f : V →ₗ[ℂ] ℂ) {N : ℕ} (hn : finrank ℂ V ≤ N)
    (hx : x ∈ ker (primary T 0))
    (hzero : ∀ j < finrank ℂ (ker (primary T 0)), f ((S ^ j) ((T ^ (N - j)) x)) = 0) :
    f ((S ^ N) x) = 0 := by
  let W := ker (primary T 0)
  have hinj : ker (T ∘ₗ W.subtype) = ⊥ := by
    refine ker_eq_bot'.mpr fun y hy ↦ Subtype.ext ?_
    have he : (y : V) ∈ T.maxGenEigenspace 0 := by
      apply End.eigenspace_le_maxGenEigenspace
      rw [End.eigenspace_zero, mem_ker]
      exact hy
    exact ((Submodule.projection_apply_of_mem_left (primary_isCompl T 0) he).symm.trans
      (mem_ker.mp y.property))
  obtain ⟨g, hg⟩ := (T ∘ₗ W.subtype).exists_leftInverse_of_injective hinj
  let L : End ℂ W := g ∘ₗ S ∘ₗ W.subtype
  have ht := primary_invariant (Commute.refl T) 0
  let v : W := ⟨(T ^ N) x, End.pow_apply_mem_of_forall_mem N ht x hx⟩
  have hpow (j : ℕ) (hj : j ≤ N) :
      ((L ^ j) v : V) = (S ^ j) ((T ^ (N - j)) x) := by
    induction j with
    | zero => simp [v]
    | succ j ih =>
      let z : W := ⟨(S ^ (j + 1)) ((T ^ (N - (j + 1))) x),
        End.pow_apply_mem_of_forall_mem _ (primary_invariant h 0) _ <|
          End.pow_apply_mem_of_forall_mem _ ht x hx⟩
      have heq : S ((L ^ j) v : V) = T z := by
        rw [ih (by omega), ← mul_apply_eq_comp S, ← pow_succ',
          show N - j = N - (j + 1) + 1 by omega, pow_succ' T, mul_apply_eq_comp T,
          ← mul_apply_eq_comp, (h.pow_right (j + 1)).symm.eq, mul_apply_eq_comp]
      rw [pow_succ', mul_apply_eq_comp]
      change (g (S ((L ^ j) v : V)) : V) = z
      rw [heq]
      exact congrArg Subtype.val (LinearMap.congr_fun hg z)
  have hinit (j : ℕ) (hj : j < finrank ℂ W) : (f ∘ₗ W.subtype) ((L ^ j) v) = 0 := by
    rw [comp_apply, Submodule.subtype_apply, hpow j (hj.le.trans (W.finrank_le.trans hn))]
    exact hzero j hj
  have hz := vanish_of_initial L v _ hinit N
  rwa [comp_apply, Submodule.subtype_apply, hpow N le_rfl, Nat.sub_self, pow_zero,
    one_apply_eq_self] at hz

private lemma keep_primary {T S : End ℂ V} (h : Commute T S) (x : V) (f : V →ₗ[ℂ] ℂ)
    {N r : ℕ} (hn : finrank ℂ V + r ≤ N)
    (hz : ∀ i j : ℕ, i + j = N → r < i → f ((S ^ j) ((T ^ i) x)) = 0) :
    f ((S ^ N) x) = f ((S ^ N) (primary T 0 x)) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  have hx : x - primary T 0 x ∈ ker (primary T 0) := by
    rw [mem_ker, map_sub, ← mul_apply_eq_comp, show primary T 0 * primary T 0 = primary T 0
      from Submodule.isIdempotentElem_projection (primary_isCompl T 0), sub_self]
  refine vanish_on_complement h _ f (by omega) hx fun j hj ↦ ?_
  have hd := (primary T 0).finrank_range_add_finrank_ker
  rw [primary, Submodule.range_projection] at hd
  unfold primary at hj
  rw [map_sub, pow_zero_on_primary T (primary_mem T 0 x) (by omega), sub_zero]
  exact hz _ _ (by omega) (by omega)


private lemma primary_nil (X : End ℂ V) (a : ℂ) :
    (X - a • 1) ^ finrank ℂ V * primary X a = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  have hx := primary_mem X a x
  rw [End.maxGenEigenspace_eq_genEigenspace_finrank, End.genEigenspace_nat, mem_ker] at hx
  exact hx

private lemma trace_primary_pow (X : End ℂ V) (a : ℂ) (n : ℕ) :
    trace ℂ V (primary X a * X ^ n) =
      (finrank ℂ (X.maxGenEigenspace a) : ℂ) * a ^ n := by
  let P := primary X a
  have hc := primary_commute (Commute.refl X) a
  induction n with
  | zero =>
    rw [pow_zero, mul_one, pow_zero, mul_one, primary,
      (LinearMap.IsIdempotentElem.isProj_range _ <|
        Submodule.isIdempotentElem_projection (primary_isCompl X a)).trace,
      Submodule.range_projection]
  | succ n ih =>
    have hc' : Commute (X - a • 1) (P * X ^ n) :=
      (hc.symm.mul_right (Commute.self_pow X n)).sub_left (Algebra.commute_algebraMap_left a _)
    have hn : IsNilpotent ((X - a • 1) * (P * X ^ n)) := by
      refine ⟨finrank ℂ V + 1, ?_⟩
      rw [hc'.mul_pow, pow_succ', pow_succ' (P * _), ← mul_assoc, mul_assoc (X - _),
        ← mul_assoc _ P, primary_nil, zero_mul, mul_zero, zero_mul]
    have ht := (isNilpotent_trace_of_isNilpotent hn).eq_zero
    rw [hc'.eq, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul, sub_eq_zero,
      mul_assoc, ← pow_succ] at ht
    rw [ht, ih, pow_succ, mul_left_comm, mul_comm a]

private lemma primary_zero {X : End ℂ V} {a : ℂ} (ha : ¬ X.HasEigenvalue a) :
    primary X a = 0 := by
  have hbot : X.maxGenEigenspace a = ⊥ := by
    rw [End.maxGenEigenspace_eq_genEigenspace_finrank]
    by_contra h
    exact ha (End.hasEigenvalue_of_hasGenEigenvalue (End.hasGenEigenvalue_iff.mpr h))
  exact LinearMap.ext fun x ↦ Submodule.mem_bot ℂ |>.mp <| hbot ▸ primary_mem X a x

private lemma sum_primary (X : End ℂ V) (s : Finset ℂ)
    (hs : ∀ a, X.HasEigenvalue a → a ∈ s) : ∑ a ∈ s, primary X a = 1 := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : x ∈ ⨆ b, X.maxGenEigenspace b := X.iSup_maxGenEigenspace_eq_top.symm ▸
    Submodule.mem_top
  refine Submodule.iSup_induction X.maxGenEigenspace (motive := fun y ↦
    (∑ a ∈ s, primary X a) y = (1 : End ℂ V) y) hx ?_ (by simp) ?_
  · intro b y hy
    by_cases hb : X.HasEigenvalue b
    · rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem b (hs b hb)]
      · rw [primary_apply _ _ hy, ite_eq_left rfl, one_apply_eq_self]
      · intro a _ ha
        rw [primary_apply _ _ hy, ite_eq_right (Ne.symm ha)]
    · have h := primary_apply X b hy
      rw [primary_zero hb, LinearMap.zero_apply, ite_eq_left rfl] at h
      rw [← h, map_zero, map_zero]
  · intro y z hy hz
    rw [map_add, map_add, hy, hz]

private lemma primary_mul_mem (X Y : End ℂ V) (a b : ℂ) :
    primary X a * primary Y b ∈
      End.maxGenEigenspace (mulLeft ℂ X - mulRight ℂ Y) (a - b) := by
  have hl : primary X a * primary Y b ∈ End.maxGenEigenspace (mulLeft ℂ X) a := by
    refine (End.mem_maxGenEigenspace (mulLeft ℂ X) _ _).mpr ⟨finrank ℂ V, ?_⟩
    have h : mulLeft ℂ X - a • 1 = mulLeft ℂ (X - a • 1) := by
      refine LinearMap.ext fun Z ↦ ?_
      rw [mulLeft_apply ℂ (X - _), sub_mul, smul_mul_assoc, one_mul]
      rfl
    rw [h, pow_mulLeft, mulLeft_apply, ← mul_assoc, primary_nil, zero_mul]
  have hr : primary X a * primary Y b ∈ End.maxGenEigenspace (mulRight ℂ Y) b := by
    refine (End.mem_maxGenEigenspace (mulRight ℂ Y) _ _).mpr ⟨finrank ℂ V, ?_⟩
    have h : mulRight ℂ Y - b • 1 = mulRight ℂ (Y - b • 1) := by
      refine LinearMap.ext fun Z ↦ ?_
      rw [mulRight_apply ℂ (Y - _), mul_sub, mul_smul_comm, mul_one]
      rfl
    have hc : Commute (primary Y b) (Y - b • 1) :=
      (primary_commute (Commute.refl Y) b).sub_right (Algebra.commute_algebraMap_right b _)
    rw [h, pow_mulRight, mulRight_apply, mul_assoc, (hc.pow_right _).eq, primary_nil, mul_zero]
  have h := End.genEigenspace_inf_le_add (mulLeft ℂ X) ((-1 : ℂ) • mulRight ℂ Y) a
    (-1 * b) ⊤ ⊤ ((commute_mulLeft_right (R := ℂ) X Y).smul_right (-1 : ℂ))
    ⟨hl, End.genEigenspace_le_smul _ b (-1 : ℂ) ⊤ hr⟩
  simpa only [neg_one_smul, neg_one_mul, ← sub_eq_add_neg, top_add] using h

private def eigenvalues (X : End ℂ V) := X.charpoly.roots.toFinset

private lemma mem_eigenvalues (X : End ℂ V) (a : ℂ) :
    a ∈ eigenvalues X ↔ X.HasEigenvalue a := by
  rw [eigenvalues, Multiset.mem_toFinset, Polynomial.mem_roots X.charpoly_monic.ne_zero,
    End.hasEigenvalue_iff_isRoot_charpoly]

private lemma primary_difference (X Y : End ℂ V) (C : Finset ℂ)
    (hC : ∀ a, X.HasEigenvalue a → Y.HasEigenvalue a → a ∈ C) :
    primary (mulLeft ℂ X - mulRight ℂ Y) 0 (1 : End ℂ V) =
      ∑ a ∈ C, primary X a * primary Y a := by
  classical
  let s := C ∪ eigenvalues X ∪ eigenvalues Y
  have hX := sum_primary X s (fun a ha ↦ by simp [s, mem_eigenvalues, ha])
  have hY := sum_primary Y s (fun a ha ↦ by simp [s, mem_eigenvalues, ha])
  have h : (1 : End ℂ V) = ∑ a ∈ s, ∑ b ∈ s, primary X a * primary Y b := by
    simp only [← Finset.mul_sum, hX, hY, mul_one]
  rw [h, map_sum]
  refine (Finset.sum_congr rfl (g := fun a ↦ primary X a * primary Y a) ?_).trans ?_
  · intro a ha
    rw [map_sum, Finset.sum_eq_single_of_mem a ha, primary_apply _ _ (primary_mul_mem X Y a a)]
    · simp
    · intro b _ hb
      rw [primary_apply _ _ (primary_mul_mem X Y a b), ite_eq_right (sub_ne_zero.mpr (Ne.symm hb))]
  · symm
    refine Finset.sum_subset (fun a ha ↦ by simp [s, ha]) ?_
    intro a _ ha
    by_cases hx : X.HasEigenvalue a
    · rw [primary_zero (show ¬ Y.HasEigenvalue a from fun hy ↦ ha (hC a hx hy)), mul_zero]
    · rw [primary_zero hx, zero_mul]


private lemma trace_eq_common (X Y : End ℂ V) (C : Finset ℂ)
    (hC : ∀ a, X.HasEigenvalue a → Y.HasEigenvalue a → a ∈ C)
    {N r : ℕ} (hn : finrank ℂ V ^ 2 + r ≤ N)
    (hz : ∀ i j : ℕ, i + j = N → r < i →
      trace ℂ V (((mulLeft ℂ X - mulRight ℂ Y) ^ i) 1 * Y ^ j) = 0) :
    trace ℂ V (Y ^ N) = ∑ a ∈ C, trace ℂ V (primary X a * (primary Y a * Y ^ N)) := by
  have hc := (commute_mulLeft_right (R := ℂ) X Y).sub_left (Commute.refl _)
  have hd : finrank ℂ (End ℂ V) + r ≤ N := by
    simpa only [End, finrank_linearMap, sq] using hn
  have h := keep_primary hc 1 (trace ℂ V) hd fun i j hij hi ↦ by
    rw [pow_mulRight, mulRight_apply]
    exact hz i j hij hi
  rwa [pow_mulRight, mulRight_apply, mulRight_apply, one_mul, primary_difference X Y C hC,
    Finset.sum_mul, map_sum, show (fun a ↦ trace ℂ V (primary X a * primary Y a * Y ^ N)) =
      (fun a ↦ trace ℂ V (primary X a * (primary Y a * Y ^ N))) from
        funext fun _ ↦ by rw [mul_assoc]] at h

open Filter

/-- Linear equations in a finite-dimensional space hold simultaneously as soon as each
holds eventually. A basis of the equations suffices. -/
private lemma eventually_all_equations {ι κ : Type*} {l : Filter ι}
    (v : ι → V) (L : κ → V →ₗ[ℂ] ℂ) (h : ∀ y, ∀ᶠ x in l, L y (v x) = 0) :
    ∀ᶠ x in l, ∀ y, L y (v x) = 0 := by
  obtain ⟨s, hs, -, hspan, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range L)
  have hev : ∀ᶠ x in l, ∀ f ∈ s, f (v x) = 0 := by
    refine s.eventually_all.mpr fun f hf ↦ ?_
    obtain ⟨y, rfl⟩ := hs hf
    exact h y
  refine hev.mono fun x hx y ↦ ?_
  have hle : Submodule.span ℂ (Set.range L) ≤
      ker (LinearMap.applyₗ (v x) : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ) := by
    rw [← hspan]
    exact Submodule.span_le.mpr fun f hf ↦ hx f hf
  exact hle (Submodule.subset_span (Set.mem_range_self y))

/-- A single finite set contains all eigenvalues shared with any fixed member of the
family, for almost every other member in the given ultrafilter. -/
private lemma common_eigenvalues {ι : Type*} (X : ι → End ℂ V) (u : Ultrafilter ι) :
    ∃ C : Finset ℂ, ∀ y, ∀ᶠ x in u,
      ∀ a, (X x).HasEigenvalue a → (X y).HasEigenvalue a → a ∈ C := by
  classical
  let A := {a | ∀ᶠ x in u, (X x).HasEigenvalue a}
  have ha : A.Finite := by
    by_contra h
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h (finrank ℂ V + 1)
    have hev : ∀ᶠ x in u, ∀ a ∈ s, (X x).HasEigenvalue a :=
      s.eventually_all.mpr fun _ h ↦ hs h
    obtain ⟨x, hx⟩ := hev.exists
    have hsub : s ⊆ eigenvalues (X x) := fun a h ↦ (mem_eigenvalues _ _).mpr (hx a h)
    have hle := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    rw [LinearMap.charpoly_natDegree, hcard] at hle
    exact (Nat.lt_irrefl _) hle
  refine ⟨ha.toFinset, fun y ↦ ?_⟩
  have hev : ∀ᶠ x in u, ∀ a ∈ eigenvalues (X y), (X x).HasEigenvalue a → a ∈ A := by
    refine (eigenvalues _).eventually_all.mpr fun a _ ↦ ?_
    rcases u.em (fun x ↦ (X x).HasEigenvalue a) with h | h
    · exact Eventually.of_forall fun _ _ ↦ h
    · exact h.mono fun _ hn h ↦ (hn h).elim
  exact hev.mono fun _ hx a ha' hb ↦ ha.mem_toFinset.mpr (hx a ((mem_eigenvalues _ _).mpr hb) ha')

/-- Finite-length rigidity of periodic traces. Let the \(X_t\) be arbitrary complex
endomorphisms of a \(D\)-dimensional space. If the mixed traces
\(\mathrm{tr}(X_s^k X_t^{N-k})\) have zero differences of every order above \(r\)
at \(k=0\), and \(D^2+r\le N\), the traces \(\mathrm{tr}(X_t^N)\) take only finitely
many values. No regularity in the parameter or invertibility of the letters is required. -/
theorem finite_range_trace_pow_of_mixed {ι : Type*} (X : ι → End ℂ V)
    {N r : ℕ} (hn : finrank ℂ V ^ 2 + r ≤ N)
    (hz : ∀ s t, ∀ i j : ℕ, i + j = N → r < i →
      trace ℂ V (((mulLeft ℂ (X s) - mulRight ℂ (X t)) ^ i) 1 * X t ^ j) = 0) :
    (Set.range fun t ↦ trace ℂ V (X t ^ N)).Finite := by
  classical
  let R := Set.range fun t ↦ trace ℂ V (X t ^ N)
  by_contra hinf
  have : Infinite R := Set.infinite_coe_iff.mpr hinf
  choose p hp using fun z : R ↦ z.property
  let F := X ∘ p
  let u := hyperfilter R
  obtain ⟨C, hC⟩ := common_eigenvalues F u
  let v (x : R) : ℂ × (C → End ℂ V) := (1, fun a ↦ primary (F x) a)
  let L (y : R) : ℂ × (C → End ℂ V) →ₗ[ℂ] ℂ :=
    (y : ℂ) • LinearMap.fst ℂ _ _ -
      ∑ a : C, trace ℂ V ∘ₗ mulRight ℂ (primary (F y) a * F y ^ N) ∘ₗ
        LinearMap.proj a ∘ₗ LinearMap.snd ℂ _ _
  have heq (x y : R) :
      L y (v x) = (y : ℂ) - ∑ a ∈ C, trace ℂ V (primary (F x) a * (primary (F y) a * F y ^ N)) := by
    simp only [L, v, LinearMap.sub_apply, LinearMap.smul_apply, fst_apply, smul_eq_mul,
      mul_one, LinearMap.sum_apply, comp_apply, snd_apply, proj_apply, mulRight_apply]
    rw [← Finset.sum_attach C]
    rfl
  have hev : ∀ᶠ x in u, ∀ y, L y (v x) = 0 := by
    refine eventually_all_equations v L fun y ↦ (hC y).mono fun x hxy ↦ ?_
    rw [heq, sub_eq_zero, ← trace_eq_common (F x) (F y) C hxy hn (hz (p x) (p y))]
    exact (hp y).symm
  let B (d : C → Fin (finrank ℂ V + 1)) := ∑ a : C, (d a : ℂ) * (a : ℂ) ^ N
  have hfin := (Set.finite_range B).preimage (f := (Subtype.val : R → ℂ))
    Subtype.val_injective.injOn
  refine hfin.notMem_hyperfilter <| hev.mono fun x hx ↦ ?_
  let d (a : C) : Fin (finrank ℂ V + 1) :=
    ⟨finrank ℂ ((F x).maxGenEigenspace a), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩
  refine ⟨d, ?_⟩
  have h := hx x
  rw [heq, sub_eq_zero] at h
  rw [h, ← Finset.sum_attach C]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← mul_assoc, show primary (F x) a * primary (F x) a = primary (F x) a from
    Submodule.isIdempotentElem_projection (primary_isCompl _ _), trace_primary_pow]

end MPSTensor.Dicke

