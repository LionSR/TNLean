/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Irreducible.Periodic
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.CyclicBoundaryIntersection
import QICLean.Kraus.Wielandt.SpanGrowth.AlgebraSpan
import TNLean.Algebra.OrthogonalSectors
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicPrimitiveGroundSpace
import TNLean.MPS.CanonicalForm.Periodic.CyclicBlockedWordSpan
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.Transfer.Primitivity.ShitovBounds
import QICLean.Kraus.IrreducibleAction
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Quantitative cyclic word-span threshold and open-chain intersection for periodic blocks

For any periodic MPS tensor \(A\) of period \(m\) and bond dimension \(D_j \le D\),
combining cyclic primitive-sector resolution, Shitov's quadratic quantum Wielandt bound
on the smallest cyclic sector \(j_*\) (of dimension \(s_* \le D / m\), giving block
injectivity at \(k_* = s_*^2 + 2 s_* - 3\)), smallest-sector propagation to every cyclic
sector at blocked length \(k_* + 1\), and three-block selector spanning gives an explicit
quadratic threshold \(L_{\mathrm{cyc}}(D) = 6 D^2\) such that for every \(L \ge 6 D^2\),
the length-\(L\) word span of \(A\) equals the cyclic-shift subspace \(\mathcal{C}(Q, L)\)
for a family of nonzero mutually orthogonal cyclic projections \(Q_u\)
(\(u \in \mathbb{Z}/m\mathbb{Z}\)) satisfying \(Q_u A^i = A^i Q_{u+1}\).

From this cyclic word-span equality and left-canonical normalization, we establish:
* smallest-sector propagation of block injectivity across cyclic sectors;
* nondegeneracy of the trace pairing between length-\(n\) words and the opposite cyclic degree;
* the one-step open-chain intersection property for \(n \ge L_0\): a vector whose first-letter
  and last-letter restrictions all lie in \(\mathcal{G}_{n+1}(A)\) lies in
  \(\mathcal{G}_{n+2}(A)\);
* inductive propagation of \(\mathcal{G}_{L_0+1}(B) \le \mathcal{G}_{L_0+1}(A)\) to all
  lengths \(N \ge L_0 + 1\).

## References

* Perez-Garcia--Verstraete--Wolf--Cirac, arXiv:quant-ph/0608197, direct-sum lemma.
* De las Cuevas--Cirac--Schuch--Perez-Garcia, arXiv:1708.00029, Lemma `bdcf`.
* Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations (3.10)--(3.11).
* Shitov, *Growth in Matrix Algebras and a Conjecture of Pérez-García, Verstraete, Wolf and
  Cirac*, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators
open MPTensor

namespace MPSTensor

/-- Explicit quadratic single-block cyclic word-span threshold \(6 D^2\) for periodic blocks
of bond dimension at most \(D\). -/
def periodicWordSpanBound (D : ℕ) : ℕ := 6 * D ^ 2

/-- Bundle of cyclic orthogonal projections attached to a periodic block \(A\) of period \(m\),
satisfying \(Q_u A^i = A^i Q_{u+1}\) and spanning \(\mathcal{C}(Q, L)\) for all
\(L \ge L_0\). -/
structure PeriodicCyclicSpanData {α : Type*} [Fintype α] {D : ℕ}
    (A : MPTensor α (Fin D)) (m L₀ : ℕ) [NeZero m] where
  /-- Cyclic sector orthogonal projections indexed by \(\mathbb{Z}/m\mathbb{Z}\). -/
  Q : ZMod m → Matrix (Fin D) (Fin D) ℂ
  /-- Each sector projection is an orthogonal projection. -/
  proj : ∀ u, IsOrthogonalProjection (Q u)
  /-- Each sector projection is nonzero. -/
  ne_zero : ∀ u, Q u ≠ 0
  /-- Distinct sector projections are mutually orthogonal. -/
  ortho : ∀ u v, u ≠ v → Q u * Q v = 0
  /-- Resolution of the identity. -/
  sum_eq_one : ∑ u : ZMod m, Q u = 1
  /-- Cyclic shift intertwining \(Q_u A^i = A^i Q_{u+1}\). -/
  shift : ∀ u i, Q u * A i = A i * Q (u + 1)
  /-- Exact cyclic word span at every length \(L \ge L_0\). -/
  wordSpan_eq : ∀ L, L₀ ≤ L → Kraus.wordSpan A L = cyclicMatrixSubspace Q L

/-- The cyclic projections multiply as \(Q_uQ_v=\delta_{uv}Q_u\). -/
theorem PeriodicCyclicSpanData.mul_eq_ite {α : Type*} [Fintype α] {D m L₀ : ℕ} [NeZero m]
    {A : MPTensor α (Fin D)} (C : PeriodicCyclicSpanData A m L₀) (u v : ZMod m) :
    C.Q u * C.Q v = if u = v then C.Q u else 0 := by
  split_ifs with h
  · rw [← h, (C.proj u).2]
  · exact C.ortho u v h

private theorem proj_shift_evalWord {α : Type*} {D m : ℕ} [NeZero m]
    (A : MPTensor α (Fin D)) (P : ZMod m → Matrix (Fin D) (Fin D) ℂ)
    (hShift : ∀ u i, P (u + 1) * A i = A i * P u)
    (u : ZMod m) (w : List α) :
    P (u + (w.length : ZMod m)) * Kraus.evalWord A w = Kraus.evalWord A w * P u := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Kraus.evalWord_cons]
    rw [← add_assoc, ← Matrix.mul_assoc, hShift (u + (w.length : ZMod m)) a,
      Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

/-- For an irreducible tensor with cyclic sectors, the words of the length required by the shift
relation span all matrices from sector `v` to sector `u`, by Burnside's theorem. -/
private theorem mem_span_sector_evalWord {α : Type*} {D m : ℕ} [NeZero m] [NeZero D]
    (A : MPTensor α (Fin D)) (hIrr : Kraus.IsIrreducibleFamily A) {dim : ZMod m → ℕ}
    {P : ZMod m → Matrix (Fin D) (Fin D) ℂ} {V : (u : ZMod m) → Matrix (Fin D) (Fin (dim u)) ℂ}
    (hOrtho : ∀ u v, u ≠ v → P u * P v = 0) (hShift : ∀ u i, P (u + 1) * A i = A i * P u)
    (hIso : ∀ u, (V u)ᴴ * V u = 1) (hV : ∀ u, V u * (V u)ᴴ = P u) (u v : ZMod m)
    (N : Matrix (Fin (dim u)) (Fin (dim v)) ℂ) :
    N ∈ Submodule.span ℂ {X | ∃ w : List α, v + w.length = u ∧
      (V u)ᴴ * Kraus.evalWord A w * V v = X} := by
  obtain ⟨n, hn⟩ := Kraus.exists_cumulativeSpan_eq_top_of_algSpan_eq_top A
    (Matrix.burnside_matrix A (Kraus.isIrreducibleAction_of_isIrreducibleFamily A hIrr))
  have key (X : Matrix (Fin D) (Fin D) ℂ) : (V u)ᴴ * X * V v ∈ Submodule.span ℂ
      {X | ∃ w : List α, v + w.length = u ∧ (V u)ᴴ * Kraus.evalWord A w * V v = X} := by
    have hX : X ∈ Kraus.cumulativeSpan A n := hn ▸ Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨w, -, rfl⟩ := hX
      by_cases hw : v + w.length = u
      · exact Submodule.subset_span ⟨w, hw, rfl⟩
      · have h : Kraus.evalWord A w * V v = P (v + w.length) * Kraus.evalWord A w * V v := by
          rw [proj_shift_evalWord A P hShift, Matrix.mul_assoc, ← hV v, Matrix.mul_assoc, hIso,
            Matrix.mul_one]
        have hu : (V u)ᴴ * P u = (V u)ᴴ := by
          rw [← hV u, ← Matrix.mul_assoc, hIso, Matrix.one_mul]
        rw [Matrix.mul_assoc, h, ← hu, Matrix.mul_assoc _ (P u), Matrix.mul_assoc (P _),
          ← Matrix.mul_assoc (P u), hOrtho _ _ (Ne.symm hw)]
        simp
    | zero => simp
    | add X Y _ _ hX hY => simpa only [Matrix.mul_add, Matrix.add_mul] using add_mem hX hY
    | smul c X _ hX =>
      simpa only [Matrix.mul_smul, Matrix.smul_mul] using Submodule.smul_mem _ c hX
  have h := key (V u * N * (V v)ᴴ)
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hIso, Matrix.mul_one,
    ← Matrix.mul_assoc, hIso, Matrix.one_mul] at h

/-- **Smallest-sector propagation of cyclic-sector block injectivity:**
for an irreducible cyclic-sector resolution of period `m`, if one sector `u₀` has full word span
at blocked length `k` (`Kraus.IsNBlkInjective (B u₀) k`), then every other sector `u ≠ u₀` has
full word span at blocked length `k + 1`. -/
theorem isNBlkInjective_succ_of_cyclicSector_ne {α : Type*} {D m : ℕ} [NeZero m]
    (A : MPTensor α (Fin D)) (hIrr : Kraus.IsIrreducibleFamily A)
    {dim : ZMod m → ℕ} (hdim : ∀ u, 0 < dim u)
    (B : (u : ZMod m) → MPTensor (Fin m → α) (Fin (dim u)))
    {P : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    {V : (u : ZMod m) → Matrix (Fin D) (Fin (dim u)) ℂ}
    (hProj : ∀ u, IsOrthogonalProjection (P u))
    (hOrtho : ∀ u v, u ≠ v → P u * P v = 0)
    (hShift : ∀ u i, P (u + 1) * A i = A i * P u)
    (hIso : ∀ u, (V u)ᴴ * V u = 1)
    (hV : ∀ u, V u * (V u)ᴴ = P u)
    (hInt : ∀ u i, Kraus.block A m i * V u = V u * B u i)
    {u₀ u : ZMod m} (hne : u ≠ u₀) {k : ℕ}
    (hk : Kraus.IsNBlkInjective (B u₀) k) :
    Kraus.IsNBlkInjective (B u) (k + 1) := by
  have : NeZero (dim u) := ⟨(hdim u).ne'⟩
  have : NeZero D := ⟨fun hD ↦ by
    subst hD
    simpa [Matrix.mul_apply] using congrFun (congrFun (hIso u) 0) 0⟩
  have hPV (v : ZMod m) : P v * V v = V v := by
    rw [← hV v, Matrix.mul_assoc, hIso v, Matrix.mul_one]
  -- A word that maps sector `v` to sector `v'` intertwines the two inclusions.
  have hword {v v' : ZMod m} {w : List α} (hw : v + w.length = v') :
      Kraus.evalWord A w * V v = V v' * ((V v')ᴴ * Kraus.evalWord A w * V v) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V v'), hV, ← Matrix.mul_assoc, ← hw,
      proj_shift_evalWord A P hShift, Matrix.mul_assoc, hPV]
  -- Words of `B v` are compressions of words of `A` of length divisible by `m`.
  have hB (v : ZMod m) (n : ℕ) (τ : Fin n → Fin m → α) :
      Kraus.evalWord (Kraus.block A m) (List.ofFn τ) * V v =
        V v * Kraus.evalWord (B v) (List.ofFn τ) :=
    Kraus.evalWord_intertwine _ _ _ (hInt v) _
  have hcompress {X : Matrix (Fin D) (Fin D) ℂ} (hX : X ∈ Kraus.wordSpan A ((k + 1) * m)) :
      (V u)ᴴ * X * V u ∈ Kraus.wordSpan (B u) (k + 1) := by
    rw [← Kraus.wordSpan_block] at hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨τ, rfl⟩ := hX
      rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hIso, Matrix.one_mul]
      exact Submodule.subset_span ⟨τ, rfl⟩
    | zero => simp
    | add X Y _ _ hX hY => simpa only [Matrix.mul_add, Matrix.add_mul] using add_mem hX hY
    | smul c X _ hX =>
      simpa only [Matrix.mul_smul, Matrix.smul_mul] using Submodule.smul_mem _ c hX
  have hlift (M : Matrix (Fin (dim u₀)) (Fin (dim u₀)) ℂ) :
      ∃ Z ∈ Kraus.wordSpan A (k * m), Z * V u₀ = V u₀ * M := by
    have hM : M ∈ Kraus.wordSpan (B u₀) k := hk.symm ▸ Submodule.mem_top
    rw [← Kraus.wordSpan_block]
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨σ, rfl⟩ := hM
      exact ⟨_, Submodule.subset_span ⟨σ, rfl⟩, hB u₀ k σ⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add M N _ _ hM hN =>
      obtain ⟨Z, hZ, h⟩ := hM
      obtain ⟨Y, hY, h'⟩ := hN
      exact ⟨Z + Y, add_mem hZ hY, by rw [Matrix.add_mul, h, h', Matrix.mul_add]⟩
    | smul c M _ hM =>
      obtain ⟨Z, hZ, h⟩ := hM
      exact ⟨c • Z, Submodule.smul_mem _ c hZ, by rw [Matrix.smul_mul, h, Matrix.mul_smul]⟩
  set r := (u - u₀).val
  have hm : 0 < m := NeZero.pos m
  have hrm : r < m := ZMod.val_lt _
  have hr : ((r : ℕ) : ZMod m) = u - u₀ := ZMod.natCast_zmod_val _
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h ↦ hne (sub_eq_zero.mp (by rw [← hr, h]; simp))
  -- Whole periods of the outer words are absorbed into the full matrix algebra of sector `u₀`.
  have hprod (w₁ w₃ : List α) (h₁ : u₀ + w₁.length = u) (h₃ : u + w₃.length = u₀)
      (M : Matrix (Fin (dim u₀)) (Fin (dim u₀)) ℂ) :
      (V u)ᴴ * Kraus.evalWord A w₁ * V u₀ * M * ((V u₀)ᴴ * Kraus.evalWord A w₃ * V u) ∈
        Kraus.wordSpan (B u) (k + 1) := by
    have e₁ : w₁.length % m = r := by
      rw [← ZMod.val_natCast, show (w₁.length : ZMod m) = u - u₀ by rw [← h₁]; ring]
    have e₃ : (w₃.length + r) % m = 0 := by
      refine Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp ?_)
      rw [Nat.cast_add, hr, ← h₃]; ring
    have l₁ : r ≤ w₁.length := e₁ ▸ Nat.mod_le _ _
    have l₃ : m - r ≤ w₃.length := by
      by_contra h
      rw [Nat.mod_eq_of_lt (by omega)] at e₃
      omega
    obtain ⟨a, c, rfl, ha⟩ : ∃ a c, w₁ = a ++ c ∧ a.length = r :=
      ⟨_, _, (List.take_append_drop r w₁).symm, by simp [l₁]⟩
    obtain ⟨c', b, rfl, hb⟩ : ∃ c' b, w₃ = c' ++ b ∧ b.length = m - r :=
      ⟨_, _, (List.take_append_drop (w₃.length - (m - r)) w₃).symm, by simp; omega⟩
    have hua : u₀ + (a.length : ZMod m) = u := by rw [ha, hr]; ring
    have hub : u + (b.length : ZMod m) = u₀ := by
      rw [hb, Nat.cast_sub hrm.le, hr]; simp
    have hc : u₀ + (c.length : ZMod m) = u₀ := by
      rw [List.length_append, Nat.cast_add, ← add_assoc, hua] at h₁
      have : (c.length : ZMod m) = 0 := by simpa using h₁
      simp [this]
    obtain ⟨Z, hZ, hZV⟩ := hlift
      ((V u₀)ᴴ * Kraus.evalWord A c * V u₀ * M * ((V u₀)ᴴ * Kraus.evalWord A c' * V u₀))
    have hmem : Kraus.evalWord A a * Z * Kraus.evalWord A b ∈ Kraus.wordSpan A ((k + 1) * m) := by
      rw [show (k + 1) * m = r + k * m + (m - r) by rw [Nat.succ_mul]; omega,
        Kraus.wordSpan_add, Kraus.wordSpan_add]
      exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (ha ▸ Kraus.evalWord_mem_wordSpan A a) hZ)
        (hb ▸ Kraus.evalWord_mem_wordSpan A b)
    convert hcompress hmem using 1
    calc _ = (V u)ᴴ * Kraus.evalWord A a * (Kraus.evalWord A c * V u₀) * M *
          ((V u₀)ᴴ * Kraus.evalWord A c' * (Kraus.evalWord A b * V u)) := by
          simp only [Kraus.evalWord_append, Matrix.mul_assoc]
      _ = (V u)ᴴ * Kraus.evalWord A a * (Z * V u₀) * ((V u₀)ᴴ * Kraus.evalWord A b * V u) := by
          rw [hword hc, hword hub, hZV]; simp only [Matrix.mul_assoc]
      _ = (V u)ᴴ * Kraus.evalWord A a * Z * (Kraus.evalWord A b * V u) := by
          rw [hword hub]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hall (X : Matrix (Fin (dim u)) (Fin (dim u₀)) ℂ)
      (Y : Matrix (Fin (dim u₀)) (Fin (dim u)) ℂ) :
      X * Y ∈ Kraus.wordSpan (B u) (k + 1) := by
    induction mem_span_sector_evalWord A hIrr hOrtho hShift hIso hV u u₀ X
      using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨w₁, h₁, rfl⟩ := hX
      induction mem_span_sector_evalWord A hIrr hOrtho hShift hIso hV u₀ u Y
        using Submodule.span_induction with
      | mem Y hY =>
        obtain ⟨w₃, h₃, rfl⟩ := hY
        simpa only [Matrix.mul_one] using hprod w₁ w₃ h₁ h₃ 1
      | zero => simp
      | add X Y _ _ hX hY => simpa only [Matrix.mul_add] using add_mem hX hY
      | smul c X _ hX => simpa only [Matrix.mul_smul] using Submodule.smul_mem _ c hX
    | zero => simp
    | add X Y _ _ hX hY => simpa only [Matrix.add_mul] using add_mem hX hY
    | smul c X _ hX => simpa only [Matrix.smul_mul] using Submodule.smul_mem _ c hX
  refine Submodule.eq_top_iff'.mpr fun N ↦ ?_
  let z : Fin (dim u₀) := ⟨0, hdim u₀⟩
  have hN : ∑ j, N * Matrix.single j z (1 : ℂ) * Matrix.single z j (1 : ℂ) = N := by
    simp_rw [Matrix.mul_assoc, Matrix.single_mul_single_same, ← Matrix.mul_sum, one_mul,
      Matrix.sum_single_one, Matrix.mul_one]
  exact hN ▸ sum_mem fun j _ ↦ hall _ _

/-- **Quantitative single-block cyclic word-span theorem:**
for every periodic block \(A\) of period \(m\) and bond dimension \(D_j \le D\), the period
satisfies \(m \le D_j\), and there exist nonzero mutually orthogonal cyclic projections
\(Q_u\) (\(u \in \mathbb{Z}/m\mathbb{Z}\)) such that the length-\(L\) word span equals
\(\mathcal{C}(Q, L)\) for every \(L \ge 6 D^2\). -/
theorem exists_cyclic_wordSpan_eq_of_isPeriodic {α : Type*} [Fintype α] {D D_j m : ℕ}
    (A : MPTensor α (Fin D_j)) (hA : IsPeriodic m A) (hD_le : D_j ≤ D) :
    let _ : NeZero m := ⟨Nat.ne_of_gt hA.period_pos⟩
    m ≤ D_j ∧ Nonempty (PeriodicCyclicSpanData A m (periodicWordSpanBound D)) := by
  classical
  have hm_pos : 0 < m := hA.period_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  obtain ⟨dim, hdim, B, P, V, ρ, hP, hρ, hSep, hProj, hSum, hShift, hIso, hV, hInt, _⟩ :=
    hA.exists_cyclic_primitive_sector_resolution
  have : ∀ j, NeZero (dim j) := fun j ↦ ⟨(hdim j).ne'⟩
  have htr (j : Fin m) : Matrix.trace (P j) = (dim j : ℂ) := by
    rw [← hV j, Matrix.trace_mul_comm, hIso j, Matrix.trace_one, Fintype.card_fin]
  have hsum_dim : ∑ j : Fin m, dim j = D_j := by
    have : (∑ j : Fin m, (dim j : ℂ)) = D_j := by
      simp_rw [← htr, ← Matrix.trace_sum, hSum, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast this
  have hm_le : m ≤ D_j := by
    calc m = ∑ _ : Fin m, 1 := by simp
      _ ≤ ∑ j : Fin m, dim j := Finset.sum_le_sum fun j _ ↦ hdim j
      _ = D_j := hsum_dim
  -- The projections indexed by `ZMod m`, and their sign-flipped family `Q`.
  let e : ZMod m ≃+* Fin m := (ZMod.finEquiv m).symm
  have hP_ortho {u v : ZMod m} (huv : u ≠ v) : P (e u) * P (e v) = 0 :=
    Matrix.mul_eq_zero_of_isOrthogonalProjection_of_sum_eq_one hProj hSum (e.injective.ne huv)
  have hP_shift (u : ZMod m) (i : α) : P (e (u + 1)) * A i = A i * P (e u) := by
    rw [map_add, map_one]; exact hShift (e u) i
  let Q : ZMod m → Matrix (Fin D_j) (Fin D_j) ℂ := fun u ↦ P (e (-u))
  have hQ_sum : ∑ u : ZMod m, Q u = 1 :=
    (Fintype.sum_bijective _ (e.bijective.comp neg_bijective) _ _ fun _ ↦ rfl).trans hSum
  have hQ_ne (u : ZMod m) : Q u ≠ 0 := fun h ↦ (hdim (e (-u))).ne' <| by
    have h' := htr (e (-u))
    rw [show P (e (-u)) = 0 from h, Matrix.trace_zero] at h'
    exact_mod_cast h'.symm
  have hQ_shift (u : ZMod m) (i : α) : Q u * A i = A i * Q (u + 1) := by
    rw [← hP_shift, show -(u + 1) + 1 = -u by ring]
  -- Quantitative simultaneous word-span threshold via Shitov's bound on the smallest sector `j_*`
  -- (`m * dim j_* ≤ D`) propagated across all cyclic sectors.
  have hSpanB : ∃ q : ℕ, q * m ≤ periodicWordSpanBound D ∧ WordTupleSpanTop B q := by
    obtain ⟨jStar, _, hjStar_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m)) dim
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let sStar : ℕ := dim jStar
    have hsStar_pos : 1 ≤ sStar := hdim jStar
    have hm_sStar_le : m * sStar ≤ D := by
      calc m * sStar = ∑ _ : Fin m, sStar := by simp
        _ ≤ ∑ j : Fin m, dim j := Finset.sum_le_sum fun j _ ↦ hjStar_min j (Finset.mem_univ j)
        _ = D_j := hsum_dim
        _ ≤ D := hD_le
    let kStar : ℕ := sStar ^ 2 + 2 * sStar - 3
    let L₀ : ℕ := kStar + 1
    have hL₀_pos : 0 < L₀ := Nat.succ_pos kStar
    have hNorm_star : Kraus.IsNormal (B jStar) :=
      isNormal_of_hasComplementaryFixedPointGap_with_posDef (hP jStar) (hρ jStar)
    have hBlk_star : Kraus.IsNBlkInjective (B jStar) kStar :=
      isNBlkInjective_of_isNormal_of_bondDim_le_shitov (B jStar) hNorm_star le_rfl le_rfl
    have hBlk0 (j : Fin m) : Kraus.IsNBlkInjective (B j) L₀ := by
      obtain ⟨u, rfl⟩ := e.surjective j
      obtain ⟨v, rfl⟩ := e.surjective jStar
      by_cases huv : u = v
      · subst huv
        exact isNBlkInjective_of_isNormal_of_bondDim_le_shitov _ hNorm_star le_rfl
          (Nat.le_succ kStar)
      · exact isNBlkInjective_succ_of_cyclicSector_ne A hA.irreducible
          (dim := fun u ↦ dim (e u)) (fun u ↦ hdim (e u)) (fun u ↦ B (e u))
          (P := fun u ↦ P (e u)) (V := fun u ↦ V (e u)) (fun u ↦ hProj (e u))
          (fun _ _ ↦ hP_ortho) hP_shift (fun u ↦ hIso (e u)) (fun u ↦ hV (e u))
          (fun u ↦ hInt (e u)) huv hBlk_star
    have hL₀_succ_le : L₀ + 1 ≤ 2 * sStar ^ 2 := by
      dsimp only [L₀, kStar]
      rcases eq_or_lt_of_le hsStar_pos with hs1 | hs2
      · rw [← hs1]; decide
      · have : 3 ≤ sStar ^ 2 + 2 * sStar := by nlinarith only [hs2]
        have : 2 * sStar ≤ sStar ^ 2 + 1 := by nlinarith only []
        omega
    refine ⟨max L₀ (3 * (m - 1) * (L₀ + 1)), ?_,
      wordTupleSpanTop_of_ge_of_isNBlkInjective B hL₀_pos hBlk0 hSep le_rfl⟩
    have hSq : m * m * (2 * sStar ^ 2) ≤ 2 * D ^ 2 :=
      (by ring : m * m * (2 * sStar ^ 2) = 2 * (m * sStar) ^ 2).trans_le
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm_sStar_le 2))
    dsimp only [periodicWordSpanBound]
    rw [← Nat.mul_max_mul_right, max_le_iff]
    constructor
    · calc L₀ * m ≤ 2 * sStar ^ 2 * (m * m) :=
            Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left m hm_pos)
        _ ≤ 6 * D ^ 2 := by rw [Nat.mul_comm]; omega
    · calc 3 * (m - 1) * (L₀ + 1) * m = 3 * (m * (m - 1) * (L₀ + 1)) := by ring
        _ ≤ 3 * (m * m * (2 * sStar ^ 2)) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul
              (Nat.mul_le_mul_left m (Nat.sub_le m 1)) hL₀_succ_le)
        _ ≤ 6 * D ^ 2 := by omega
  obtain ⟨q, hqm_le, hq_span⟩ := hSpanB
  have hqm_span : Kraus.wordSpan A (q * m) = cyclicMatrixSubspace Q (q * m) :=
    wordSpan_eq_cyclicMatrixSubspace_of_blocked_sector_span A Q B V hIso
      (by simpa only [hV] using hSum) hInt
      (fun j ↦ ⟨-(e.symm j), by simp [Q, hV j]⟩) hQ_shift hq_span
  refine ⟨hm_le, ⟨⟨Q, fun u ↦ hProj _, hQ_ne, fun u v huv ↦ hP_ortho (neg_injective.ne huv), hQ_sum,
    hQ_shift, fun L hL ↦ ?_⟩⟩⟩
  exact wordSpan_eq_cyclicMatrixSubspace_of_ge A Q (fun u ↦ (hProj _).1) hQ_shift
    hA.leftCanonical hqm_span (hqm_le.trans hL)

/-! ### Trace nondegeneracy and the one-step open-chain intersection -/

/-- Trace nondegeneracy on the opposite cyclic degree: a matrix of boundary degree \(n\)
orthogonal in trace to every length-\(n\) word of \(A\) (with \(n \ge L_0\)) vanishes. -/
theorem eq_zero_of_trace_mul_evalWord_eq_zero {α : Type*} [Fintype α] {D m L₀ : ℕ} [NeZero m]
    {A : MPTensor α (Fin D)} (C : PeriodicCyclicSpanData A m L₀)
    {n : ℕ} (hn : L₀ ≤ n) {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X ∈ cyclicBoundarySpace C.Q n)
    (htr : ∀ σ : Fin n → α, Matrix.trace (X * Kraus.evalWord A (List.ofFn σ)) = 0) :
    X = 0 := by
  refine groundSpaceMap_injOn_of_adjoint_mem_wordSpan A n (cyclicBoundarySpace C.Q n)
    (fun Y hY ↦ ?_) hX (Submodule.zero_mem _) ?_
  · rw [C.wordSpan_eq n hn]
    exact (conjTranspose_mem_cyclicMatrixSubspace_iff fun u ↦ (C.proj u).1).mpr hY
  · funext σ
    rw [map_zero, groundSpaceMap_apply, Matrix.trace_mul_comm]
    exact htr σ

/-- **One-step open-chain intersection property for a periodic block:** for \(n \ge L_0\),
the vectors all of whose first-letter and last-letter restrictions lie in
\(\mathcal{G}_{n+1}(A)\) are exactly those of \(\mathcal{G}_{n+2}(A)\).
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations (3.10)--(3.11). -/
theorem PeriodicCyclicSpanData.groundSpace_eq_restriction_intersection
    {α : Type*} [Fintype α] {D m L₀ : ℕ} [NeZero m]
    {A : MPTensor α (Fin D)} (hLeft : IsLeftCanonical A) (C : PeriodicCyclicSpanData A m L₀)
    {n : ℕ} (hn : L₀ ≤ n) :
    ((⨅ b : α, (groundSpace A (n + 1)).comap (restrictLastₗ b)) ⊓
      ⨅ a : α, (groundSpace A (n + 1)).comap (restrictFirstₗ a)) =
      groundSpace A (n + 2) :=
  groundSpace_eq_restriction_intersection_of_cyclic_wordSpan A C.Q (fun u ↦ (C.proj u).1)
    C.mul_eq_ite C.sum_eq_one C.shift hLeft (C.wordSpan_eq n hn)

/-- The original boundary spaces of a periodic tensor satisfy the one-step
intersection at all sufficiently large lengths, without a residue restriction.
Source: Nachtergaele, arXiv:cond-mat/9410110, equations (3.10)--(3.11). -/
theorem IsPeriodic.exists_eventually_groundSpace_restriction_intersection
    {α : Type*} [Fintype α] {D m : ℕ} {A : MPTensor α (Fin D)} (hA : IsPeriodic m A) :
    ∃ n₀, ∀ n ≥ n₀,
      ((⨅ b : α, (groundSpace A (n + 1)).comap (restrictLastₗ b)) ⊓
        ⨅ a : α, (groundSpace A (n + 1)).comap (restrictFirstₗ a)) =
        groundSpace A (n + 2) := by
  have : NeZero m := ⟨hA.period_pos.ne'⟩
  obtain ⟨-, ⟨C⟩⟩ := exists_cyclic_wordSpan_eq_of_isPeriodic A hA le_rfl
  exact ⟨_, fun n hn ↦ C.groundSpace_eq_restriction_intersection hA.leftCanonical hn⟩

/-- Ground-space inclusion at length \(L_0 + 1\) propagates inductively to all lengths
\(N \ge L_0 + 1\). -/
theorem groundSpace_le_of_groundSpace_le_succ {α : Type*} [Fintype α] {D₁ D₂ m L₀ : ℕ} [NeZero m]
    {B : MPTensor α (Fin D₁)} {A : MPTensor α (Fin D₂)}
    (hLeft : IsLeftCanonical A) (C : PeriodicCyclicSpanData A m L₀)
    (hBase : groundSpace B (L₀ + 1) ≤ groundSpace A (L₀ + 1)) :
    ∀ N, L₀ + 1 ≤ N → groundSpace B N ≤ groundSpace A N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact hBase
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [← C.groundSpace_eq_restriction_intersection hLeft (by omega : L₀ ≤ k)]
    intro ψ hψ
    simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
    exact ⟨fun j ↦ ih (groundSpace_inLeftGround B (k + 1) hψ j),
      fun i ↦ ih (groundSpace_inRightGround B (k + 1) hψ i)⟩

end MPSTensor
