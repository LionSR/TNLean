/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.Network.CoherentSum
public import TNLean.PEPS.Tensor.Region.RegionGroundSpace

/-!
# Coherent sums of PEPS on a region

The contraction of a direct sum of PEPS tensors over a connected region, and its ground space.
If a bond crosses the boundary of the region, the ground space is the sum of the ground spaces of
the summands.
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean.PEPS.Tensor

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I]
  {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

omit [Fintype V] [Fintype I] in
private theorem constant_of_compatible_region {R : Finset V}
    (hR : (Γ.induce (R : Set V)).Preconnected) (A : I → Tensor Γ d)
    (η : (e : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e}) → CoherentBond A e.val)
    (l : {w : V // w ∈ R} → I)
    (h : ∀ v (e : IncidentEdge Γ v.val),
      (η ⟨e.val, isRegionIncidentEdge_of_regionVertex R v e⟩).1 = l v)
    (u v : {w : V // w ∈ R}) : l u = l v := by
  apply Relation.reflTransGen_le_of_equivalence_of_le (Setoid.ker l).iseqv _ u v
    ((SimpleGraph.reachable_iff_reflTransGen (G := Γ.induce (R : Set V)) u v).mp (hR u v))
  intro x y hxy
  have hxy' : Γ.Adj x.val y.val := hxy
  let e := ManyBody.Edge.ofAdj hxy'
  rcases ManyBody.Edge.ofAdj_endpoints hxy' with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact (h x ⟨e, Or.inl hx⟩).symm.trans (h y ⟨e, Or.inr hy⟩)
  · exact (h x ⟨e, Or.inr hx⟩).symm.trans (h y ⟨e, Or.inl hy⟩)

open Classical in
/-- The contraction of a coherent sum over a nonempty connected region with fixed labels on the
crossing bonds: the summand of branch `i` occurs if all crossing labels belong to `i`. -/
theorem openRegionWeight_coherentSum {R : Finset V} (hne : R.Nonempty)
    (hR : (Γ.induce (R : Set V)).Preconnected) (A : I → Tensor Γ d) (c : I → ℂ) (root : V)
    (μ : RegionBoundaryConfig (coherentSum A c root) R) :
    openRegionWeight (coherentSum A c root) R μ =
      ∑ i, (if root ∈ R then c i else 1) • ∑ ν : RegionBoundaryConfig (A i) R,
        (if ∀ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e},
            (coherentBondEquiv A e.val).symm (μ e) = ⟨i, ν e⟩ then (1 : ℂ) else 0) •
          openRegionWeight (A i) R ν := by
  funext σ
  obtain ⟨w₀, hw₀⟩ := hne
  let C := (e : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e}) → CoherentBond A e.val
  let entry (η : C) (l : {w : V // w ∈ R} → I) := ∏ w : {w : V // w ∈ R},
    branchEntry A c root w.val (fun e ↦ η ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩)
      (σ w) (l w)
  let bd (η : C) : Prop := ∀ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e},
    (coherentBondEquiv A e.val).symm (μ e) =
      η ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩
  let encode (i : I) (γ : RegionIncidentConfig (A i) R) : C := fun e ↦ ⟨i, γ e⟩
  calc
    openRegionWeight (coherentSum A c root) R μ σ =
        ∑ η : C, ∑ l, if bd η then entry η l else 0 := by
      unfold openRegionWeight
      apply Fintype.sum_equiv
        (Equiv.piCongrRight fun e : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} ↦
          coherentBondEquiv A e.val).symm
      intro η
      have h1 : (regionIncidentBoundaryLabel (coherentSum A c root) R η = μ) ↔
          bd ((Equiv.piCongrRight fun e : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} ↦
            coherentBondEquiv A e.val).symm η) := by
        rw [funext_iff]
        refine forall_congr' fun e ↦ ?_
        exact ⟨fun h ↦ congrArg (coherentBondEquiv A e.val).symm h.symm,
          fun h ↦ ((coherentBondEquiv A e.val).symm.injective h).symm⟩
      by_cases h : regionIncidentBoundaryLabel (coherentSum A c root) R η = μ
      · rw [ite_eq_left h]
        simp only [ite_eq_left (h1.mp h)]
        exact Fintype.prod_sum _
      · rw [ite_eq_right h]
        simp only [ite_eq_right (mt h1.mpr h), Finset.sum_const_zero]
    _ = ∑ l, ∑ η : C, if bd η then entry η l else 0 := Finset.sum_comm
    _ = ∑ i, (if root ∈ R then c i else 1) * ∑ γ : RegionIncidentConfig (A i) R,
          if bd (encode i γ) then regionIncidentWeight (A i) R γ σ else 0 := by
      symm
      refine Fintype.sum_of_injective (fun (i : I) (_ : {w : V // w ∈ R}) ↦ i)
        (fun i j h ↦ congrFun h ⟨w₀, hw₀⟩) _ _ ?_ ?_
      · intro l hl
        refine Finset.sum_eq_zero fun η _ ↦ ?_
        by_contra hn
        have hn' : entry η l ≠ 0 := fun h ↦ hn (by rw [h, ite_self])
        have hc (v : {w : V // w ∈ R}) (e : IncidentEdge Γ v.val) :
            (η ⟨e.val, isRegionIncidentEdge_of_regionVertex R v e⟩).1 = l v := by
          by_contra h
          exact (Finset.prod_ne_zero_iff.mp hn' v (Finset.mem_univ v))
            (dite_eq_right fun hall ↦ h (hall e))
        exact hl ⟨l ⟨w₀, hw₀⟩, funext (constant_of_compatible_region hR A η l hc ⟨w₀, hw₀⟩)⟩
      · intro i
        rw [Finset.mul_sum]
        refine Fintype.sum_of_injective (encode i)
          (fun x y h ↦ funext fun e ↦ Fin.ext
            (congrArg (fun z : CoherentBond A e.val ↦ z.2.val) (congrFun h e))) _ _ ?_ ?_
        · intro η hη
          by_contra hn
          have hn' : entry η (fun _ ↦ i) ≠ 0 := fun h ↦ hn (by rw [h, ite_self])
          have ht (e : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e}) : (η e).1 = i := by
            by_contra h
            obtain ⟨w, hw, hwe⟩ : ∃ w, ∃ _ : w ∈ R, e.val.val.1 = w ∨ e.val.val.2 = w :=
              e.property.elim (fun h ↦ ⟨_, h, Or.inl rfl⟩) fun h ↦ ⟨_, h, Or.inr rfl⟩
            exact (Finset.prod_ne_zero_iff.mp hn' ⟨w, hw⟩ (Finset.mem_univ _))
              (dite_eq_right fun hall ↦ h (hall ⟨e.val, hwe⟩))
          refine hη ⟨fun e ↦ Fin.cast (congrArg (fun j ↦ (A j).bondDim e.val) (ht e)) (η e).2, ?_⟩
          funext e
          apply Sigma.ext (ht e).symm
          exact (Fin.heq_ext_iff (congrArg (fun j ↦ (A j).bondDim e.val) (ht e).symm)).mpr rfl
        · intro γ
          rw [mul_ite, mul_zero]
          congr 1
          simp only [entry, branchEntry, encode, implies_true, dite_true, Fin.cast_refl, id_eq,
            Finset.prod_mul_distrib, regionIncidentWeight]
          congr 1
          have h1 : (∏ w : {w : V // w ∈ R}, if w.val = root then c i else 1) =
              if root ∈ R then c i else 1 := by
            split_ifs with hroot
            · rw [Fintype.prod_eq_single (⟨root, hroot⟩ : {w : V // w ∈ R}) fun w hw ↦
                ite_eq_right fun h ↦ hw (Subtype.ext h), ite_eq_left rfl]
            · exact Finset.prod_eq_one fun w _ ↦
                ite_eq_right fun h : w.val = root ↦ hroot (h ▸ w.property)
          exact h1.symm
    _ = _ := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
      simp only [openRegionWeight, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.sum_eq_single (regionIncidentBoundaryLabel (A i) R γ)]
      · rw [ite_eq_left rfl, ite_mul, one_mul, zero_mul]
        rfl
      · intro ν _ hν
        rw [ite_eq_right hν.symm, mul_zero]
      · simp

/-- **Ground space of a coherent sum on a connected region.** If at least one bond crosses the
boundary of the region and no coefficient vanishes, the ground space is the sum of the ground spaces
of the branches. Without a crossing bond only the sum of the states with the given coefficients
remains. -/
theorem regionGroundSpace_coherentSum {R : Finset V} (hne : R.Nonempty)
    (hR : (Γ.induce (R : Set V)).Preconnected) (A : I → Tensor Γ d) {c : I → ℂ}
    (hc : ∀ i, c i ≠ 0) (root : V)
    (hbd : ∃ e : Edge Γ, ManyBody.IsRegionBoundaryEdge R e) :
    regionGroundSpace (coherentSum A c root) R = ⨆ i, regionGroundSpace (A i) R := by
  classical
  apply le_antisymm
  · rw [regionGroundSpace_le_iff]
    intro μ
    rw [openRegionWeight_coherentSum hne hR]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ν _ ↦
      Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i
        (openRegionWeight_mem_regionGroundSpace (A i) R ν)))
  · refine iSup_le fun k ↦ (regionGroundSpace_le_iff _ _ _).mpr fun ν ↦ ?_
    obtain ⟨e₀, he₀⟩ := hbd
    let μ : RegionBoundaryConfig (coherentSum A c root) R :=
      fun e ↦ coherentBondEquiv A e.val ⟨k, ν e⟩
    have hμ (e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}) :
        (coherentBondEquiv A e.val).symm (μ e) = ⟨k, ν e⟩ := Equiv.symm_apply_apply _ _
    have h1 := openRegionWeight_coherentSum hne hR A c root μ
    simp only [hμ] at h1
    have hk : (if root ∈ R then c k else 1) ≠ 0 := by split_ifs <;> simp [hc]
    rw [Finset.sum_eq_single k, Finset.sum_eq_single ν, ite_eq_left (fun _ ↦ rfl), one_smul] at h1
    · refine (Submodule.smul_mem_iff _ hk).mp ?_
      rw [← h1]
      exact openRegionWeight_mem_regionGroundSpace _ R _
    · intro ν' _ hν'
      rw [ite_eq_right, zero_smul]
      exact fun h ↦ hν' (funext fun e ↦ by simpa using (h e).symm)
    · simp
    · intro i _ hi
      rw [Finset.sum_eq_zero, smul_zero]
      intro ν' _
      rw [ite_eq_right, zero_smul]
      exact fun h ↦ hi (congrArg Sigma.fst (h ⟨e₀, he₀⟩)).symm
    · simp

end TNLean.PEPS.Tensor
