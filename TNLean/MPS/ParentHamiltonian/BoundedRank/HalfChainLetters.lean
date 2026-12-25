/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.Word
public import TNLean.MPS.ParentHamiltonian.BoundedRank.ChainObservables
public import TNLean.MPS.ParentHamiltonian.BoundedRank.CornerIsometry
public import TNLean.MPS.ParentHamiltonian.BoundedRank.WeakClosure

/-!
# Letters of a compressed half chain

Let the quasi-local algebra of the chain be represented on a Hilbert space on which the translation
by one site to the left is implemented by a unitary \(U\). Let \(\mathcal B\) be the algebra of the
local observables of the left half chain and \(p\) a projection in its weak closure such that
\(p\mathcal Bp\) is a full matrix algebra and \(p\le UpU^\dagger\). Then the compression to \(p\)
of the observables of the sites \([-n, 0)\) is given by words in one family of matrices
\(A_1,\dots,A_d\) with \(\sum_s A_s^\dagger A_s=1\): the matrix unit \(|\sigma\rangle\langle\tau|\)
is mapped to \((A^\sigma)^\dagger A^\tau\).

Context: Matsui's theorem as quoted in arXiv:2011.12127, lines 2146--2153.
-/

@[expose] public section

open MPSTensor SpinChain
open SpinSystem (quasiLocalTranslation)
open scoped Matrix BigOperators ComplexOrder

namespace TNLean.MPS.ParentHamiltonian

variable {d : ℕ} [NeZero d] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] [InnerProductSpace ℂ H] [NormedAddCommGroup H] in
/-- An observable of the last \(m\) sites of the half chain is one of the last \(N\ge m\) sites. -/
lemma exists_leftObservable_eq_of_le {m N : ℕ} (h : m ≤ N) (X : Matrix (Cfg d m) (Cfg d m) ℂ) :
    ∃ Y : Matrix (Cfg d N) (Cfg d N) ℂ, leftObservable d N Y = leftObservable d m X := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact ⟨_, leftObservable_one_appendObservable k m X⟩

/-- The represented local observables of the left half chain. -/
noncomputable def halfChainAlgebra (π : QuasiLocalAlgebra (Fin d) →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {y | ∃ n X, π (leftObservable d n X) = y}
  mul_mem' := by
    rintro _ _ ⟨m, X, rfl⟩ ⟨n, Y, rfl⟩
    obtain ⟨X', hX⟩ := exists_leftObservable_eq_of_le (le_max_left m n) X
    obtain ⟨Y', hY⟩ := exists_leftObservable_eq_of_le (le_max_right m n) Y
    exact ⟨_, X' * Y', by rw [map_mul, map_mul, hX, hY]⟩
  add_mem' := by
    rintro _ _ ⟨m, X, rfl⟩ ⟨n, Y, rfl⟩
    obtain ⟨X', hX⟩ := exists_leftObservable_eq_of_le (le_max_left m n) X
    obtain ⟨Y', hY⟩ := exists_leftObservable_eq_of_le (le_max_right m n) Y
    exact ⟨_, X' + Y', by rw [map_add, map_add, hX, hY]⟩
  algebraMap_mem' r := ⟨0, algebraMap ℂ _ r, by rw [AlgHomClass.commutes, AlgHomClass.commutes]⟩
  star_mem' := by
    rintro _ ⟨n, X, rfl⟩
    exact ⟨n, star X, by rw [map_star, map_star]⟩

variable (π : QuasiLocalAlgebra (Fin d) →⋆ₐ[ℂ] (H →L[ℂ] H))

lemma leftObservable_mem_halfChainAlgebra (n : ℕ) (X : Matrix (Cfg d n) (Cfg d n) ℂ) :
    π (leftObservable d n X) ∈ halfChainAlgebra π := ⟨n, X, rfl⟩

/-- The represented matrices of the last site of the left half chain. -/
noncomputable def lastSite : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  π.comp ((leftObservable d 1).comp
    (Matrix.reindexStarAlgEquiv ℂ ℂ (Equiv.funUnique (Fin 1) (Fin d)).symm).toStarAlgHom)

lemma lastSite_single (s t : Fin d) :
    lastSite π (Matrix.single s t 1) =
      π (leftObservable d 1 (Matrix.single (fun _ ↦ s) (fun _ ↦ t) 1)) := by
  change π (leftObservable d 1 (Matrix.reindex _ _ (Matrix.single s t 1))) = _
  rw [Matrix.reindex_apply, Matrix.submatrix_single_equiv]
  rfl

lemma lastSite_mem (X : Matrix (Fin d) (Fin d) ℂ) : lastSite π X ∈ halfChainAlgebra π :=
  ⟨1, _, rfl⟩

variable {π} {U : H →L[ℂ] H} (hU : star U * U = 1)
  (hUπ : ∀ X, U * π X * star U = π (quasiLocalTranslation ℤ (Fin d) (-1) X))

include hUπ

/-- A product observable of the sites \([-(n+1), -1)\) and \(-1\). -/
lemma pi_leftObservable_appendObservable (n : ℕ) (Y : Matrix (Cfg d n) (Cfg d n) ℂ)
    (X : Matrix (Cfg d 1) (Cfg d 1) ℂ) :
    π (leftObservable d (n + 1) (appendObservable Y X)) =
      U * π (leftObservable d n Y) * star U * π (leftObservable d 1 X) := by
  rw [hUπ, translation_leftObservable, ← map_mul,
    ← leftObservable_one_appendObservable n 1 X, ← map_mul, appendObservable_mul, mul_one, one_mul]

lemma lastSite_commute_conj {b : H →L[ℂ] H} (hb : b ∈ halfChainAlgebra π)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    lastSite π X * (U * b * star U) = U * b * star U * lastSite π X := by
  obtain ⟨n, Y, rfl⟩ := hb
  change π (leftObservable d 1 _) * _ = _ * π (leftObservable d 1 _)
  rw [← pi_leftObservable_appendObservable hUπ, hUπ, translation_leftObservable, ← map_mul,
    ← leftObservable_one_appendObservable n 1, ← map_mul, appendObservable_mul, mul_one, one_mul]

lemma conj_mem_halfChainAlgebra {b : H →L[ℂ] H} (hb : b ∈ halfChainAlgebra π) :
    U * b * star U ∈ halfChainAlgebra π := by
  obtain ⟨n, Y, rfl⟩ := hb
  exact ⟨n + 1, _, by rw [hUπ, translation_leftObservable]⟩

/-- The half-chain algebra is spanned by the products of a translated observable and a matrix
of the last site. -/
lemma mem_of_forall_conj_mul_lastSite {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : (H →L[ℂ] H) →ₗ[ℂ] M) (S : Submodule ℂ M)
    (h : ∀ b ∈ halfChainAlgebra π, ∀ X, f (U * b * star U * lastSite π X) ∈ S)
    {b : H →L[ℂ] H} (hb : b ∈ halfChainAlgebra π) : f b ∈ S := by
  obtain ⟨n, Y, rfl⟩ := hb
  obtain ⟨Y', hY⟩ := exists_leftObservable_eq_of_le (Nat.le_succ n) Y
  rw [← hY]
  let g : Matrix (Cfg d (n + 1)) (Cfg d (n + 1)) ℂ →ₗ[ℂ] M :=
    { toFun := fun Z ↦ f (π (leftObservable d (n + 1) Z))
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply] }
  refine mem_of_forall_appendObservable_mem g S (fun Z X ↦ ?_) Y'
  change f (π (leftObservable d (n + 1) (appendObservable Z X))) ∈ S
  rw [pi_leftObservable_appendObservable hUπ]
  obtain ⟨X', rfl⟩ := (Matrix.reindexStarAlgEquiv ℂ ℂ
    (Equiv.funUnique (Fin 1) (Fin d)).symm).surjective X
  exact h _ (leftObservable_mem_halfChainAlgebra π n Z) X'

include hU

/-- The matrices of the last site commute with the translated weak closure of the half-chain
algebra. -/
lemma lastSite_commute_conj_of_mem_weakClosure (hU' : U * star U = 1) {y : H →L[ℂ] H}
    (hy : y ∈ weakClosure (halfChainAlgebra π).toSubalgebra) (X : Matrix (Fin d) (Fin d) ℂ) :
    lastSite π X * (U * y * star U) = U * y * star U * lastSite π X := by
  have h := commute_of_mem_weakClosure (a := star U * lastSite π X * U) hy fun b hb ↦ by
    have := lastSite_commute_conj hUπ hb X
    calc star U * lastSite π X * U * b
        = star U * (lastSite π X * (U * b * star U)) * U := by
          rw [mul_assoc (star U) (_ * _) U, mul_assoc (lastSite π X), mul_assoc (U * b), hU,
            mul_one]
          simp only [mul_assoc]
      _ = b * (star U * lastSite π X * U) := by
          rw [this]
          calc _ = (star U * U) * b * (star U * lastSite π X * U) := by simp only [mul_assoc]
            _ = _ := by rw [hU, one_mul]
  calc lastSite π X * (U * y * star U)
      = (U * star U) * lastSite π X * (U * y * star U) := by rw [hU', one_mul]
    _ = U * (star U * lastSite π X * U * y) * star U := by simp only [mul_assoc]
    _ = U * y * star U * lastSite π X * (U * star U) := by rw [h]; simp only [mul_assoc]
    _ = _ := by rw [hU', mul_one]

/-- **The letters of a compressed half chain.** If the compression of the half-chain algebra to
\(p\) is a full matrix algebra \(j(M_k)\) and \(p\le UpU^\dagger\), then the compression of a
product \(|s\rangle\langle t|\otimes UxU^\dagger\) is given by one family of matrices,
normalized by \(\sum_s A_s^\dagger A_s=1\). -/
theorem exists_letters_of_halfChain (hU' : U * star U = 1) {p : H →L[ℂ] H} {k : ℕ} [NeZero k]
    (hpc : p ∈ weakClosure (halfChainAlgebra π).toSubalgebra)
    (j : Matrix (Fin k) (Fin k) ℂ →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hj : Function.Injective j)
    (hj1 : j 1 = p) (hcomp : ∀ b ∈ halfChainAlgebra π, ∃ x, p * b * p = j x)
    (hsurj : ∀ x, ∃ b ∈ halfChainAlgebra π, p * b * p = j x)
    (hle : U * p * star U * p = p) :
    ∃ A : Fin d → Matrix (Fin k) (Fin k) ℂ, ∑ s, (A s)ᴴ * A s = 1 ∧ ∀ s t x,
      p * (lastSite π (Matrix.single s t 1) * (U * j x * star U)) * p =
        j ((A s)ᴴ * x * A t) := by
  set 𝓑 := halfChainAlgebra π
  have hBcl {b} (hb : b ∈ 𝓑) : b ∈ weakClosure 𝓑.toSubalgebra := le_weakClosure _ hb
  have hjc (x) : j x ∈ weakClosure 𝓑.toSubalgebra := by
    obtain ⟨b, hb, h⟩ := hsurj x
    rw [← h]
    exact mul_mem (mul_mem hpc (hBcl hb)) hpc
  let j' : Matrix (Fin k) (Fin k) ℂ →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun x ↦ U * j x * star U
      map_smul' := fun r x ↦ by simp [map_smul]
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [map_add, mul_add, add_mul]
      map_mul' := fun x y ↦ by
        calc U * j (x * y) * star U = U * j x * (star U * U) * j y * star U := by
              rw [hU, mul_one, map_mul]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
      map_star' := fun x ↦ by
        rw [map_star, star_mul, star_mul, star_star, mul_assoc] }
  have hj' (x) : j' x = U * j x * star U := rfl
  have hcancel (y : H →L[ℂ] H) : star U * (U * y * star U) * U = y := by
    calc star U * (U * y * star U) * U = (star U * U) * y * (star U * U) := by
          simp only [mul_assoc]
      _ = y := by rw [hU, one_mul, mul_one]
  have hj'c (x) : j' x ∈ weakClosure 𝓑.toSubalgebra :=
    sandwich_mem_weakClosure (hjc x) U (star U) fun b hb ↦ conj_mem_halfChainAlgebra hUπ hb
  have hcomm (X x) : lastSite π X * j' x = j' x * lastSite π X :=
    lastSite_commute_conj_of_mem_weakClosure hU hUπ hU' (hjc x) X
  have hj1' : j' 1 = U * p * star U := by rw [hj', hj1]
  have hle' : j' 1 * p = p := by rw [hj1', hle]
  have hps : star p = p := by rw [← hj1, ← map_star, star_one]
  have hle'' : p * j' 1 = p := by
    have := congrArg star hle'
    rwa [star_mul, ← map_star, star_one, hps] at this
  refine (exists_letters_of_matrix_corner (lastSite π) j j' hj ?_ hcomm (by rw [hj1, hle']) ?_
    ?_).imp fun A hA ↦ ⟨hA.1, fun s t x ↦ by rw [← hA.2, hj1, hj']⟩
  · intro x y h
    exact hj (by rw [← hcancel (j x), ← hcancel (j y), ← hj', ← hj', h])
  · intro x
    let g : (Fin d → Fin d → Matrix (Fin k) (Fin k) ℂ) →ₗ[ℂ] (H →L[ℂ] H) :=
      { toFun := fun Z ↦ ∑ s, ∑ t, lastSite π (Matrix.single s t 1) * j' (Z s t)
        map_add' := fun Z W ↦ by simp [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r Z ↦ by simp [map_smul, Finset.smul_sum] }
    have h := sandwich_mem_of_finiteDimensional (hjc x) (j' 1) (j' 1) (LinearMap.range g)
      fun b hb ↦ mem_of_forall_conj_mul_lastSite hUπ
        ((LinearMap.mulRight ℂ (j' 1)).comp (LinearMap.mulLeft ℂ (j' 1))) _ (fun b hb X ↦ by
          obtain ⟨y, hy⟩ := hcomp b hb
          refine ⟨fun s t ↦ X s t • y, ?_⟩
          have h1 : j' 1 * (U * b * star U * lastSite π X) * j' 1 = lastSite π X * j' y := by
            calc _ = j' 1 * (U * b * star U) * (lastSite π X * j' 1) := by simp only [mul_assoc]
              _ = j' 1 * (U * b * star U) * j' 1 * lastSite π X := by
                rw [hcomm]; simp only [mul_assoc]
              _ = U * (p * ((star U * U) * b * (star U * U)) * p) * star U * lastSite π X := by
                rw [hj1']; simp only [mul_assoc]
              _ = _ := by rw [hU, one_mul, mul_one, hy, ← hj', hcomm]
          change _ = j' 1 * (U * b * star U * lastSite π X) * j' 1
          rw [h1]
          conv_rhs => rw [Matrix.matrix_eq_sum_single X]
          simp only [g, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_mul, map_smul,
            mul_smul_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← smul_mul_assoc, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]) hb
    obtain ⟨Z, hZ⟩ := h
    refine ⟨Z, ?_⟩
    have h2 : j' 1 * j x * j' 1 = j x := by
      have h3 : j x = p * j x * p := by rw [← hj1, ← map_mul, ← map_mul, one_mul, mul_one]
      rw [h3]
      calc j' 1 * (p * j x * p) * j' 1 = (j' 1 * p) * j x * (p * j' 1) := by
            simp only [mul_assoc]
        _ = _ := by rw [hle', hle'']
    rw [← h2, ← hZ]
    rfl
  · intro s t x
    let S : Submodule ℂ (H →L[ℂ] H) :=
      LinearMap.range (⟨⟨j, map_add j⟩, map_smul j⟩ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (H →L[ℂ] H))
    have hm : lastSite π (Matrix.single s t 1) * j' x ∈ weakClosure 𝓑.toSubalgebra :=
      mul_mem (hBcl (lastSite_mem π _)) (hj'c x)
    obtain ⟨y, hy⟩ := sandwich_mem_of_finiteDimensional hm p p S fun b hb ↦ by
      obtain ⟨y, hy⟩ := hcomp b hb
      exact ⟨y, hy.symm⟩
    exact ⟨y, by rw [hj1]; exact hy.symm⟩

/-- The compression of a matrix unit of the sites \([-n, 0)\) is a pair of words in the letters. -/
theorem compression_single_eq_words {p : H →L[ℂ] H} {k : ℕ}
    (hp : p * p = p)
    (j : Matrix (Fin k) (Fin k) ℂ →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (hj1 : j 1 = p) (hle : U * p * star U * p = p) (hle' : p * (U * p * star U) = p)
    (hpcomm : ∀ X, lastSite π X * (U * p * star U) = U * p * star U * lastSite π X)
    {A : Fin d → Matrix (Fin k) (Fin k) ℂ}
    (hA : ∀ s t x, p * (lastSite π (Matrix.single s t 1) * (U * j x * star U)) * p =
      j ((A s)ᴴ * x * A t)) (n : ℕ) (σ τ : Cfg d n) :
    p * π (leftObservable d n (Matrix.single σ τ 1)) * p =
      j ((Kraus.evalWord A (List.ofFn σ))ᴴ * Kraus.evalWord A (List.ofFn τ)) := by
  induction n with
  | zero =>
    have h1 : (Matrix.single σ τ 1 : Matrix (Cfg d 0) (Cfg d 0) ℂ) = 1 := by
      ext a b
      rw [Subsingleton.elim a σ, Subsingleton.elim b σ, Subsingleton.elim τ σ,
        Matrix.single_apply_same, Matrix.one_apply_eq]
    rw [h1, map_one, map_one, mul_one, hp]
    simp [hj1]
  | succ n ih =>
    obtain ⟨σ', s, rfl⟩ : ∃ σ' s, σ = Fin.append σ' (fun _ : Fin 1 ↦ s) :=
      ⟨fun i ↦ σ i.castSucc, σ (Fin.last n), by
        rw [Fin.append_right_eq_snoc]; exact (Fin.snoc_init_self σ).symm⟩
    obtain ⟨τ', t, rfl⟩ : ∃ τ' t, τ = Fin.append τ' (fun _ : Fin 1 ↦ t) :=
      ⟨fun i ↦ τ i.castSucc, τ (Fin.last n), by
        rw [Fin.append_right_eq_snoc]; exact (Fin.snoc_init_self τ).symm⟩
    have hw (ρ : Cfg d n) (r : Fin d) :
        Kraus.evalWord A (List.ofFn (Fin.append ρ (fun _ : Fin 1 ↦ r))) =
          Kraus.evalWord A (List.ofFn ρ) * A r := by
      rw [List.ofFn_fin_append, Kraus.evalWord_append]
      simp [Kraus.evalWord]
    rw [← appendObservable_single, pi_leftObservable_appendObservable hUπ, ← lastSite_single,
      hw, hw, Matrix.conjTranspose_mul]
    set y := π (leftObservable d n (Matrix.single σ' τ' 1)) with hy
    set E := lastSite π (Matrix.single s t 1) with hE
    have h1 : E * (U * y * star U) = U * y * star U * E :=
      lastSite_commute_conj hUπ (leftObservable_mem_halfChainAlgebra π n _) _
    calc p * (U * y * star U * E) * p
        = (p * (U * p * star U)) * (E * (U * y * star U)) * ((U * p * star U) * p) := by
          rw [hle, hle', h1]
      _ = p * ((U * p * star U) * E) * (U * y * star U) * (U * p * star U) * p := by
          simp only [mul_assoc]
      _ = p * (E * (U * (p * ((star U * U) * y * (star U * U)) * p) * star U)) * p := by
          rw [← hpcomm, ← hE]; simp only [mul_assoc]
      _ = _ := by rw [hU, one_mul, mul_one, ih, hA]; simp only [mul_assoc]

end TNLean.MPS.ParentHamiltonian
