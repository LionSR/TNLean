/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.ClusterProgram
public import TNLean.PEPS.ParentHamiltonian.Filtered.NonCommuting

/-!
# The truncated parent terms are computed in polynomial time

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), Supplemental
Material, Theorem `thm:clusterLogLocal`: the parent Hamiltonian `G^{nl}` at high temperature is
approximated by a sum of polynomially many terms on `O(log N)` interaction supports, and "each of
the terms can be computed in `O(poly(N))` time". The program is
`HighTemperature.program`; the number of its elementary operations is polynomial in `N/ε`, and the
matrices that it returns add up to `G^{nl}` within the error `ε`. The cost model is described in
`TNLean/PEPS/ParentHamiltonian/Filtered/ClusterProgram.lean`.

## Main results

* `HighTemperature.norm_sandwich_sub_approxSandwich_le` — the error of the truncated exponentials.
* `HighTemperature.exists_polynomial_computation` — the theorem.
-/

@[expose] public section

open Cslib Matrix ManyBody Finset NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.HighTemperature

open ManyBody.HighTemperature ClusterExpansion

theorem map_approxSandwich {A A' F : Type*} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A']
    [FunLike F A A'] [AlgHomClass F ℂ A A'] (f : F) (t : ℝ) (m : ℕ) (P K : A) :
    f (approxSandwich t m P K) = approxSandwich t m (f P) (f K) := by
  simp only [approxSandwich, map_mul, map_sum, map_smul, map_pow]

/-- **The error of the truncated exponentials.** -/
theorem norm_sandwich_sub_approxSandwich_le {n : Type*} [Fintype n] [DecidableEq n]
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {P K : Matrix n n ℂ} (hP : ‖P‖ ≤ 1) {r : ℕ}
    (hK : ‖K‖ ≤ r) (m : ℕ) :
    ‖sandwich t P K - approxSandwich t m P K‖ ≤ 3 * Real.exp (8 * r) * (1 / 2) ^ (m + 1) := by
  cases isEmpty_or_nonempty n with
  | inl _ =>
    rw [Subsingleton.elim (sandwich t P K - approxSandwich t m P K) 0, norm_zero]; positivity
  | inr _ =>
  have : NormOneClass (Matrix n n ℂ) := ⟨CStarRing.norm_one⟩
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hK1 : ‖(t : ℂ) • K‖ ≤ r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
    calc t * ‖K‖ ≤ 1 * r := by gcongr
      _ = r := one_mul _
  have hK2 : ‖((-(2 * t) : ℝ) : ℂ) • K‖ ≤ 2 * r := by
    rw [norm_smul, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
    calc 2 * t * ‖K‖ ≤ 2 * 1 * r := by gcongr
      _ = 2 * r := by ring
  obtain ⟨ha, ha'⟩ := norm_exp_sub_taylor_le hK1 m
  obtain ⟨hb, -⟩ := norm_exp_sub_taylor_le hK2 m
  obtain ⟨-, hb'⟩ := norm_exp_sub_taylor_le hK2 m
  have ha0 : ‖exp ((t : ℂ) • K)‖ ≤ Real.exp r :=
    (norm_exp_le_real_exp_norm _).trans (Real.exp_le_exp.mpr hK1)
  have hb0 : ‖exp (((-(2 * t) : ℝ) : ℂ) • K)‖ ≤ Real.exp (2 * r) :=
    (norm_exp_le_real_exp_norm _).trans (Real.exp_le_exp.mpr hK2)
  rw [sandwich, approxSandwich, ← Complex.coe_smul t K, ← Complex.coe_smul (-(2 * t)) K]
  set a := exp ((t : ℂ) • K)
  set b := exp (((-(2 * t) : ℝ) : ℂ) • K)
  set a' := ∑ k ∈ range (m + 1), (k.factorial : ℂ)⁻¹ • ((t : ℂ) • K) ^ k
  set b' := ∑ k ∈ range (m + 1), (k.factorial : ℂ)⁻¹ • (((-(2 * t) : ℝ) : ℂ) • K) ^ k
  set q : ℝ := (1 / 2) ^ (m + 1)
  have hq : 0 ≤ q := by positivity
  have h1 : a * P * b * P * a - a' * P * b' * P * a' =
      (a - a') * P * b * P * a + a' * P * (b - b') * P * a + a' * P * b' * P * (a - a') := by
    noncomm_ring
  have hmul : ∀ {x y z : Matrix n n ℂ} {α β γ : ℝ}, ‖x‖ ≤ α → ‖y‖ ≤ β → ‖z‖ ≤ γ →
      ‖x * P * y * P * z‖ ≤ α * β * γ := by
    intro x y z α β γ hx hy hz
    have hα := (norm_nonneg _).trans hx
    have hβ := (norm_nonneg _).trans hy
    have h2 : ∀ {u : Matrix n n ℂ} {δ : ℝ}, ‖u‖ ≤ δ → ‖u * P‖ ≤ δ := fun hu ↦
      (norm_mul_le _ _).trans ((mul_le_mul hu hP (norm_nonneg _)
        ((norm_nonneg _).trans hu)).trans_eq (mul_one _))
    exact norm_mul_le_of_le (h2 (norm_mul_le_of_le (h2 hx) hy)) hz
  rw [h1]
  refine (norm_add₃_le.trans (add_le_add (add_le_add (hmul ha hb0 ha0) (hmul ha' hb ha0))
    (hmul ha' hb' ha))).trans ?_
  have he : ∀ {x : ℝ}, x ≤ 8 * r → Real.exp x * q ≤ Real.exp (8 * r) * q := fun hx ↦
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) hq
  calc Real.exp (3 * r) * q * Real.exp (2 * r) * Real.exp r +
        Real.exp r * (Real.exp (3 * (2 * r)) * q) * Real.exp r +
        Real.exp r * Real.exp (2 * r) * (Real.exp (3 * r) * q) =
      Real.exp (3 * r + 2 * r + r) * q + Real.exp (r + 3 * (2 * r) + r) * q +
        Real.exp (r + 2 * r + 3 * r) * q := by simp only [Real.exp_add]; ring
    _ ≤ Real.exp (8 * r) * q + Real.exp (8 * r) * q + Real.exp (8 * r) * q :=
        add_le_add (add_le_add (he (by linarith)) (he (by linarith))) (he (by linarith))
    _ = _ := by ring

section Error

variable {V I E : Type} [Fintype V] [DecidableEq V] {X : V → Type} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {T : I → Finset V} {B : E → Finset V}
  [DecidableEq I]
  {Φ : Interaction X T} {P : Interaction X B}
  {h : ∀ i, Matrix (RegionConfig X (T i)) (RegionConfig X (T i)) ℂ}
  {p : ∀ e, Matrix (RegionConfig X (B e)) (RegionConfig X (B e)) ℂ}

/-- **The error of the term of one cluster.** -/
theorem norm_mobius_sub_approxTerm_le (hh : ∀ i, Φ.term i = place (T i) (h i))
    (hp : ∀ e, P.term e = place (B e) (p e)) (hΦ : ∀ i, ‖Φ.term i‖ ≤ 1) (hP : ∀ e, ‖P.term e‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {r : ℕ} {z : E × Finset I} (hz : #z.2 ≤ r) (m : ℕ) :
    ‖mobius (partialTerm Φ P t z.1) z.2 - place (region T B z) (approxTerm h p t m z)‖ ≤
      2 ^ r * (3 * Real.exp (8 * r) * (1 / 2) ^ (m + 1)) := by
  set R := region T B z
  have h1 : ∀ i ∈ z.2, placeHom R (extend X R (h i)) = Φ.term i := fun i hi ↦ by
    have hS : T i ⊆ R := (subset_biUnion_of_mem T hi).trans subset_union_right
    rw [extend, dite_eq_left hS, placeHom_apply, place_subregionPlace, hh]
  have h2 : placeHom R (extend X R (p z.1)) = P.term z.1 := by
    have hS : B z.1 ⊆ R := subset_union_left
    rw [extend, dite_eq_left hS, placeHom_apply, place_subregionPlace, hp]
  have h3 : place R (approxTerm h p t m z) = ∑ Θ ∈ z.2.powerset, (-1) ^ #(z.2 \ Θ) *
      approxSandwich t m (P.term z.1) (∑ i ∈ Θ, Φ.term i) := by
    rw [← placeHom_apply, approxTerm, map_sum]
    refine sum_congr rfl fun Θ hΘ ↦ ?_
    rw [map_smul, map_approxSandwich, h2, map_sum,
      sum_congr rfl fun i hi ↦ h1 i (mem_powerset.mp hΘ hi)]
    rcases Nat.even_or_odd #(z.2 \ Θ) with hk | hk <;> simp [hk.neg_one_pow]
  rw [h3, mobius, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ 3 * Real.exp (8 * r) * (1 / 2) ^ (m + 1))
    fun Θ hΘ ↦ ?_).trans ?_
  · rw [← mul_sub]
    have h4 : ‖∑ i ∈ Θ, Φ.term i‖ ≤ r := by
      refine (norm_sum_le_of_le _ fun i _ ↦ hΦ i).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_le_card (mem_powerset.mp hΘ)).trans hz
    have h5 := norm_sandwich_sub_approxSandwich_le ht ht1 (hP z.1) h4 m
    rcases neg_one_pow_eq_or (Matrix (Config X) (Config X) ℂ) #(z.2 \ Θ) with h6 | h6
    · rw [h6, one_mul]; exact h5
    · rw [h6, neg_one_mul, norm_neg]; exact h5
  · rw [sum_const, card_powerset, nsmul_eq_mul]
    push_cast
    gcongr
    norm_num

end Error

/-- The bound for the number of elementary operations. -/
def operations (j j' : ℕ) (ℓ : ℝ) : ℝ :=
  ℓ * (scale ℓ * (scale ℓ * (scale ℓ ^ j * scale ℓ))) +
    clusterCount j ℓ * (scale ℓ *
      ((2 * scale ℓ + 8 * ((j + 17 : ℕ) * scale ℓ) + 13) * (scale ℓ ^ j') ^ 3))

theorem polynomial_operations (j j' : ℕ) : HasPolynomialGrowth (operations j j') := by
  have hY := polynomial_scale
  exact (HasPolynomialGrowth.id.mul (hY.mul (hY.mul ((hY.pow j).mul hY)))).add
    ((polynomial_clusterCount j).mul (hY.mul
      (((((HasPolynomialGrowth.const zero_le_two).mul hY).add
        ((HasPolynomialGrowth.const (by norm_num)).mul
          ((HasPolynomialGrowth.const (Nat.cast_nonneg _)).mul hY))).add
            (.const (by norm_num))).mul ((hY.pow j').pow 3))))

/-- **The truncated parent terms at high temperature are computed in polynomial time**,
arXiv:1508.00570v2, Supplemental Material, Theorem `thm:clusterLogLocal`. Let `Δ` bound the degree
of the overlap graph of the supports, let all supports have at most `κ` sites of dimension at most
`d`, and let `t` be below a constant depending on `Δ`. For every `ε ≤ 1` there are orders `r` and
`m` such that the program returns a set of pairs of a projection and fewer than `r` terms, and for
each pair a matrix on its sites, which add up to the parent Hamiltonian within the error `ε`. The
number of elementary operations is at most `C (N/ε)^k`, where `N` is the number of projections. -/
theorem exists_polynomial_computation (Δ κ d : ℕ) (hd : 1 ≤ d) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ {V I E : Type} [Fintype V] [DecidableEq V] {X : V → Type} [∀ v, Fintype (X v)]
      [∀ v, DecidableEq (X v)] {T : I → Finset V} {B : E → Finset V}
      [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [Nonempty E]
      (Φ : Interaction X T) (P : Interaction X B)
      (h : ∀ i, Matrix (RegionConfig X (T i)) (RegionConfig X (T i)) ℂ)
      (p : ∀ e, Matrix (RegionConfig X (B e)) (RegionConfig X (B e)) ℂ)
      (_ : ∀ i, Φ.term i = place (T i) (h i)) (_ : ∀ e, P.term e = place (B e) (p e))
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (_ : ∀ v, (graph T B).degree v ≤ Δ) (_ : ∀ v, Fintype.card (X v) ≤ d)
      (_ : ∀ i, #(T i) ≤ κ) (_ : ∀ e, #(B e) ≤ κ)
      {t : ℝ} (_ : 0 ≤ t) (_ : t ≤ t₀) {ε : ℝ} (_ : 0 < ε) (_ : ε ≤ 1),
      ∃ r m : ℕ,
        ‖parentHamiltonian Φ P t -
          ∑ z ∈ (FreeM.eval (honest h p) (program X T B t r m)).1,
            place (region T B z) ((FreeM.eval (honest h p) (program X T B t r m)).2 z)‖ ≤ ε ∧
        (FreeM.countQueries (honest h p) (program X T B t r m) : ℝ) ≤
          C * (Fintype.card E / ε) ^ k := by
  set j := Nat.clog 2 (Δ ^ 2 + 1) with hj
  set j' := κ * Nat.clog 2 d with hj'
  obtain ⟨C, k, hC, hCk⟩ := (polynomial_operations j j').exists_pos
  refine ⟨1 / (16 * ((Δ : ℝ) ^ 2 + 1)), by positivity, C, k, hC, ?_⟩
  intro V I E _ _ X _ _ T B _ _ _ _ _ Φ P h p hh hp hΦ hP hΔ hX hT hB t ht htt ε hε hε1
  set N := Fintype.card E
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos (α := E)
  set ℓ : ℝ := N / ε with hℓdef
  have hℓ : 1 ≤ ℓ := (one_le_div hε).mpr (hε1.trans hN)
  have hNℓ : (N : ℝ) ≤ ℓ := le_div_self (by linarith) hε hε1
  obtain ⟨r, hr0, hr1, hr2⟩ := exists_order hℓ
  set Y := scale ℓ
  have hY1 : 1 ≤ Y := (one_le_pow₀ one_le_two).trans hr2
  have hY0 : 0 ≤ Y := by linarith
  have hrY : (r : ℝ) ≤ Y := natCast_le_scale hr2
  have hcard : (#(clusters T B r) : ℝ) ≤ clusterCount j ℓ :=
    card_clusters_le_clusterCount hΔ hNℓ hr2
  set m := (j + 17) * r with hm
  refine ⟨r, m, ?_, ?_⟩
  · -- the error
    have hΔ0 : (0 : ℝ) < 16 * ((Δ : ℝ) ^ 2 + 1) := by positivity
    have htΔ : t * (16 * ((Δ : ℝ) ^ 2 + 1)) ≤ 1 := (le_div_iff₀ hΔ0).mp htt
    have ht16 : t ≤ 1 / 16 := by nlinarith [mul_nonneg ht (sq_nonneg (Δ : ℝ))]
    set y := (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1) with hy
    have hy1 : y ≤ 1 / 2 := by
      have h1 := Real.abs_exp_sub_one_le (x := 4 * t)
        (by rw [abs_of_nonneg (by linarith)]; linarith)
      rw [abs_of_nonneg (by linarith : 0 ≤ 4 * t)] at h1
      have h2 := (le_abs_self _).trans h1
      calc y ≤ (Δ : ℝ) ^ 2 * (2 * (4 * t)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 1 / 2 := by nlinarith
    have hy0 : 0 ≤ y := mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
    set L : ℝ := 2 ^ r with hL
    have hL72 : 72 * N ≤ ε * L := by
      calc (72 : ℝ) * N = ε * (72 * ℓ) := by rw [hℓdef]; field_simp
        _ ≤ _ := by gcongr
    have hL0 : 0 < L := by positivity
    have hL1 : 1 ≤ L := one_le_pow₀ one_le_two
    have htrunc : ‖parentHamiltonian Φ P t - truncatedHamiltonian Φ P t r‖ ≤ 2 * N / L := by
      refine (norm_parentHamiltonian_sub_truncated_le hΦ hP ht hΔ (by linarith) r).trans ?_
      have h1 : y ^ r / (1 - y) ≤ (1 / 2) ^ r / (1 / 2) := by gcongr; linarith
      calc (N : ℝ) * (y ^ r / (1 - y)) ≤ N * ((1 / 2) ^ r / (1 / 2)) := by gcongr
        _ = 2 * N / L := by rw [_root_.one_div_pow, ← hL]; field_simp
    have hcount : (#(clusters T B r) : ℝ) ≤ N * (L * L ^ j) := by
      have h1 : (#(clusters T B r) : ℝ) ≤ N * ∑ q ∈ range r, ((Δ ^ 2 : ℕ) : ℝ) ^ q := by
        exact_mod_cast card_clusters_le hΔ r
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h2 : ∀ q ∈ range r, ((Δ ^ 2 : ℕ) : ℝ) ^ q ≤ L ^ j := fun q hq ↦ by
        calc ((Δ ^ 2 : ℕ) : ℝ) ^ q ≤ (2 ^ j) ^ q := by
              gcongr
              exact_mod_cast (Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _)
          _ ≤ (2 ^ j) ^ r := pow_le_pow_right₀ (one_le_pow₀ one_le_two) (mem_range.mp hq).le
          _ = L ^ j := by rw [hL, ← pow_mul, ← pow_mul, mul_comm]
      refine (sum_le_sum h2).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hL]; exact_mod_cast Nat.lt_two_pow_self.le
    have hexp : Real.exp (8 * r) ≤ L ^ 12 := by
      have h2 : Real.exp 8 ≤ 2 ^ 12 := by
        have h3 := Real.exp_one_lt_d9.le
        have h4 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h4]
        calc Real.exp 1 ^ 8 ≤ (2.7182818286 : ℝ) ^ 8 := by gcongr
          _ ≤ 2 ^ 12 := by norm_num
      calc Real.exp (8 * r) = Real.exp 8 ^ r := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ (2 ^ 12) ^ r := by gcongr
        _ = L ^ 12 := by rw [hL, ← pow_mul, ← pow_mul, mul_comm]
    have hhalf : (1 / 2 : ℝ) ^ (m + 1) ≤ (L ^ (j + 17))⁻¹ := by
      calc (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2) ^ m :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
        _ = _ := by rw [one_div, inv_pow, hm, hL, ← pow_mul, mul_comm]
    have hcomp : ‖truncatedHamiltonian Φ P t r -
        ∑ z ∈ clusters T B r, place (region T B z) (approxTerm h p t m z)‖ ≤ 3 * N / L := by
      rw [← sum_clusters, ← sum_sub_distrib]
      refine (norm_sum_le_of_le _ fun z hz ↦ norm_mobius_sub_approxTerm_le hh hp hΦ hP ht
        (by linarith) (mem_clusters.mp hz).1.le m).trans ?_
      rw [sum_const, nsmul_eq_mul]
      calc (#(clusters T B r) : ℝ) * (L * (3 * Real.exp (8 * r) * (1 / 2) ^ (m + 1))) ≤
            N * (L * L ^ j) * (L * (3 * L ^ 12 * (L ^ (j + 17))⁻¹)) := by gcongr
        _ = 3 * N / L ^ 3 := by rw [pow_add]; field_simp
        _ ≤ 3 * N / L := by
            gcongr
            exact le_self_pow₀ hL1 (by norm_num)
    rw [eval_program_fst, sum_congr rfl fun z hz ↦ by rw [eval_program_snd h p t r m hz]]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (truncatedHamiltonian Φ P t r) _).trans
      ((add_le_add htrunc hcomp).trans ?_)
    rw [← add_div, div_le_iff₀ hL0]
    linarith
  · -- the number of operations
    have hD : ∀ z ∈ clusters T B r, Fintype.card (RegionConfig X (region T B z)) ≤ d ^ (κ * r) := by
      intro z hz
      have h1 := (mem_clusters.mp hz).1
      have h2 : #(region T B z) ≤ κ * r := by
        calc #(region T B z) ≤ #(B z.1) + #(z.2.biUnion T) := card_union_le _ _
          _ ≤ κ + #z.2 * κ := add_le_add (hB _) (card_biUnion_le_card_mul _ _ _ fun i _ ↦ hT i)
          _ = κ * (#z.2 + 1) := by ring
          _ ≤ κ * r := Nat.mul_le_mul_left _ h1
      rw [Fintype.card_pi]
      calc ∏ v : {v // v ∈ region T B z}, Fintype.card (X v) ≤ ∏ _v : {v // v ∈ region T B z}, d :=
            prod_le_prod fun v _ ↦ hX v
        _ = d ^ #(region T B z) := by rw [prod_const, card_univ, Fintype.card_coe]
        _ ≤ _ := Nat.pow_le_pow_right hd h2
    have hDY : ((d ^ (κ * r) : ℕ) : ℝ) ≤ Y ^ j' := by
      have h1 : d ^ κ ≤ 2 ^ j' := by
        rw [hj', mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _
      have h2 := natCast_pow_le_scale_pow hr2 h1 le_rfl
      rw [pow_mul]; push_cast at h2 ⊢; exact h2
    have hpow : (((Δ ^ 2 + 1) ^ r : ℕ) : ℝ) ≤ Y ^ j := by
      have h2 := natCast_pow_le_scale_pow hr2 (Nat.le_pow_clog one_lt_two (Δ ^ 2 + 1)) le_rfl
      push_cast at h2 ⊢; exact h2
    have hq := countQueries_program_le h p hΔ t (r := r) (m := m) hD
    have hcc0 : 0 ≤ clusterCount j ℓ := (polynomial_clusterCount j).nonneg hℓ
    have hmY : (m : ℝ) ≤ (j + 17 : ℕ) * Y := by rw [hm, Nat.cast_mul]; gcongr
    calc (FreeM.countQueries (honest h p) (program X T B t r m) : ℝ) ≤
          (N : ℝ) * (r * (r * (((Δ ^ 2 + 1) ^ r : ℕ) * r))) +
            #(clusters T B r) * (2 ^ r * ((2 * r + 8 * m + 13) * ((d ^ (κ * r) : ℕ) : ℝ) ^ 3)) := by
          exact_mod_cast hq
      _ ≤ operations j j' ℓ := by rw [operations]; gcongr
      _ ≤ _ := hCk ℓ hℓ

end TNLean.PEPS.HighTemperature
