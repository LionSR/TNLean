/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryFactorization
public import TNLean.PEPS.Tensor.Region.OpenRegionUnion

/-!
# Open boundary contractions for an overlapping pair

Here we identify the three blocked spaces in `Overlap.IsFactorization.overlap`
in coordinates. The common region has open legs `L`, `E` and `R` to the left,
the exterior and the right. The two physical spectators are kept explicit.
We then group the actual crossing bonds of three arbitrary disjoint regions.
-/

@[expose] public section

namespace TNLean.PEPS.Overlap

section Coordinates

variable {I W D H : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup D] [Module ℂ D] [AddCommGroup H] [Module ℂ H]

private lemma mem_map_span_iff [Fintype I] (F : I → W →ₗ[ℂ] D) (M : D →ₗ[ℂ] H) (x : H) :
    x ∈ (Submodule.span ℂ (Set.range fun t : I × W ↦ F t.1 t.2)).map M ↔
      ∃ w : I → W, x = M (∑ i, F i (w i)) := by
  classical
  constructor
  · rintro ⟨v, hv, rfl⟩
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨j, t⟩, rfl⟩ := hy
      exact ⟨fun i ↦ if i = j then t else 0, by simp [apply_ite]⟩
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨w, hw⟩ := hu
      obtain ⟨z, hz⟩ := hv
      exact ⟨w + z, by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, hw, hz]⟩
    | smul k u _ hu =>
      obtain ⟨w, hw⟩ := hu
      exact ⟨k • w, by simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum, hw]⟩
  · rintro ⟨w, rfl⟩
    exact Submodule.mem_map_of_mem
      (Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨(i, w i), rfl⟩)

variable {L E R α β γ a c : Type*} [Fintype L] [Fintype E] [Fintype R]

/-- The open map with entries `B l e r s` at middle physical label `s`. -/
def block (B : L → E → R → β → ℂ) :
    (L → E → R → ℂ) →ₗ[ℂ] EuclideanSpace ℂ β where
  toFun x := WithLp.toLp 2 fun s ↦ ∑ l, ∑ e, ∑ r, x l e r * B l e r s
  map_add' x y := by
    ext s
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' k x := by
    ext s
    simp [Finset.mul_sum, mul_assoc]

variable [Fintype β]

private lemma eval_contract_sum [Fintype I] (B : L → E → R → β → ℂ)
    (w : I → Amplitude α L E R γ) (p : α) (q : γ) (s : β) :
    contract (block B) (∑ i, w i) (p, q) s =
      ∑ i, ∑ l, ∑ e, ∑ r, w i p l e r q * B l e r s := by
  change (∑ l, ∑ e, ∑ r, (∑ i, w i) p l e r q * B l e r s) = _
  simp only [Finset.sum_apply, Finset.sum_mul]
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (z : L × E × R) (i : I) ↦ w i p z.1 z.2.1 z.2.2 q * B z.1 z.2.1 z.2.2 s))

private lemma move_left (f : L → E → R → ℂ) :
    ∑ l, ∑ e, ∑ r, f l e r = ∑ e, ∑ r, ∑ l, f l e r := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun l (z : E × R) ↦ f l z.1 z.2))

/-- Contracting the left side leaves arbitrary coefficients on its exterior
boundary, on `E R` and on the right physical spectator. -/
theorem mem_left_contract_iff [Fintype a] (A : a → α → L → ℂ)
    (B : L → E → R → β → ℂ) (x : PiLp 2 (fun _ : α × γ ↦ EuclideanSpace ℂ β)) :
    x ∈ (left A).map (contract (block B)) ↔
      ∃ w : a → E → R → γ → ℂ, ∀ p q s, x (p, q) s =
        ∑ i, ∑ e, ∑ r, w i e r q * ∑ l, A i p l * B l e r s := by
  let F (i : a) : (E → R → γ → ℂ) →ₗ[ℂ] Amplitude α L E R γ :=
    { toFun z := fun p l e r q ↦ A i p l * z e r q
      map_add' z t := by funext p l e r q; simp [mul_add]
      map_smul' k z := by funext p l e r q; simp [mul_left_comm] }
  refine (mem_map_span_iff F (contract (block B)) x).trans (exists_congr fun w ↦ ?_)
  have h (p q s) : contract (block B) (∑ i, F i (w i)) (p, q) s =
      ∑ i, ∑ e, ∑ r, w i e r q * ∑ l, A i p l * B l e r s := by
    rw [eval_contract_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [move_left]
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, mul_assoc, mul_left_comm]
  simp_rw [← h]
  exact ⟨fun he _ _ _ ↦ by rw [he], fun he ↦ by ext ⟨p, q⟩ s; exact he p q s⟩

/-- Contracting the right side leaves arbitrary coefficients on `L E`, its
exterior boundary and the left physical spectator. -/
theorem mem_right_contract_iff [Fintype c] (B : L → E → R → β → ℂ)
    (C : c → R → γ → ℂ) (x : PiLp 2 (fun _ : α × γ ↦ EuclideanSpace ℂ β)) :
    x ∈ (right C).map (contract (block B)) ↔
      ∃ w : c → α → L → E → ℂ, ∀ p q s, x (p, q) s =
        ∑ j, ∑ l, ∑ e, w j p l e * ∑ r, B l e r s * C j r q := by
  let F (j : c) : (α → L → E → ℂ) →ₗ[ℂ] Amplitude α L E R γ :=
    { toFun z := fun p l e r q ↦ z p l e * C j r q
      map_add' z t := by funext p l e r q; simp [add_mul]
      map_smul' k z := by funext p l e r q; simp [mul_assoc] }
  refine (mem_map_span_iff F (contract (block B)) x).trans (exists_congr fun w ↦ ?_)
  have h (p q s) : contract (block B) (∑ j, F j (w j)) (p, q) s =
      ∑ j, ∑ l, ∑ e, w j p l e * ∑ r, B l e r s * C j r q := by
    rw [eval_contract_sum]
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, mul_comm, mul_left_comm]
  simp_rw [← h]
  exact ⟨fun he _ _ _ ↦ by rw [he], fun he ↦ by ext ⟨p, q⟩ s; exact he p q s⟩

/-- With both sides contracted only the three exterior labels are free. -/
theorem mem_both_contract_iff [Fintype a] [Fintype c] (A : a → α → L → ℂ)
    (B : L → E → R → β → ℂ) (C : c → R → γ → ℂ)
    (x : PiLp 2 (fun _ : α × γ ↦ EuclideanSpace ℂ β)) :
    x ∈ (both A C).map (contract (block B)) ↔
      ∃ w : a × c → E → ℂ, ∀ p q s, x (p, q) s =
        ∑ i, ∑ j, ∑ e, w (i, j) e * ∑ r, (∑ l, A i p l * B l e r s) * C j r q := by
  let F (k : a × c) : (E → ℂ) →ₗ[ℂ] Amplitude α L E R γ :=
    { toFun z := fun p l e r q ↦ A k.1 p l * (z e * C k.2 r q)
      map_add' z t := by funext p l e r q; simp [add_mul, mul_add]
      map_smul' k z := by funext p l e r q; simp [mul_assoc, mul_left_comm] }
  have hr : both (E := E) A C =
      Submodule.span ℂ (Set.range fun t : (a × c) × (E → ℂ) ↦ F t.1 t.2) := by
    unfold both
    congr 1
    ext z
    exact ⟨by rintro ⟨⟨i, j, f⟩, rfl⟩; exact ⟨((i, j), f), rfl⟩,
      by rintro ⟨⟨⟨i, j⟩, f⟩, rfl⟩; exact ⟨(i, j, f), rfl⟩⟩
  rw [hr]
  refine (mem_map_span_iff F (contract (block B)) x).trans (exists_congr fun w ↦ ?_)
  have h (p q s) : contract (block B) (∑ k, F k (w k)) (p, q) s =
      ∑ i, ∑ j, ∑ e, w (i, j) e * ∑ r, (∑ l, A i p l * B l e r s) * C j r q := by
    rw [eval_contract_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [move_left]
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, mul_assoc,
      mul_comm, mul_left_comm]
  simp_rw [← h]
  exact ⟨fun he _ _ _ ↦ by rw [he], fun he ↦ by ext ⟨p, q⟩ s; exact he p q s⟩

end Coordinates

open ManyBody (Edge IsRegionBoundaryEdge IsRegionIncidentEdge)
open OpenRegion (Labels bridge exterior Split)

/-- Three disjoint regions. The two overlapping regions are `X ∪ Y` and `Y ∪ Z`.
Sites outside all three are allowed. -/
structure Triplet (V : Type*) where
  /-- The left region. -/
  X : Finset V
  /-- The middle region. -/
  Y : Finset V
  /-- The right region. -/
  Z : Finset V
  /-- The first two regions are disjoint. -/
  xy : Disjoint X Y
  /-- The outer two regions are disjoint. -/
  xz : Disjoint X Z
  /-- The last two regions are disjoint. -/
  yz : Disjoint Y Z

namespace Triplet

variable {V : Type*} [LinearOrder V] {Γ : SimpleGraph V} {d : ℕ} (g : Triplet V)

/-- The exclusive and common parts of an overlapping pair. -/
def ofPair (D F : Finset V) : Triplet V where
  X := D \ F
  Y := D ∩ F
  Z := F \ D
  xy := by rw [Finset.disjoint_left]; simp; grind
  xz := by rw [Finset.disjoint_left]; simp; grind
  yz := by rw [Finset.disjoint_left]; simp; grind

theorem rightLeg : Split (exterior (Γ := Γ) g.Y g.X)
    (exterior g.Y (g.X ∪ g.Z)) (bridge g.Y g.Z) := by
  have h₁ := Finset.disjoint_left.mp g.xy
  have h₂ := Finset.disjoint_left.mp g.xz
  have h₃ := Finset.disjoint_left.mp g.yz
  constructor <;> intro e <;>
    simp only [exterior, bridge, IsRegionIncidentEdge, IsRegionBoundaryEdge, Finset.mem_union] <;>
    grind

theorem leftLeg : Split (exterior (Γ := Γ) g.Y g.Z)
    (bridge g.X g.Y) (exterior g.Y (g.X ∪ g.Z)) := by
  have h₁ := Finset.disjoint_left.mp g.xy
  have h₂ := Finset.disjoint_left.mp g.xz
  have h₃ := Finset.disjoint_left.mp g.yz
  constructor <;> intro e <;>
    simp only [exterior, bridge, IsRegionIncidentEdge, IsRegionBoundaryEdge, Finset.mem_union] <;>
    grind

/-- No edge of the graph connects the two outer regions directly. -/
def Separates (Γ : SimpleGraph V) : Prop := ∀ b : Edge Γ, ¬ bridge g.X g.Z b

variable (h : g.Separates Γ)

theorem disjointXY_Z : Disjoint (g.X ∪ g.Y) g.Z :=
  Finset.disjoint_union_left.mpr ⟨g.xz, g.yz⟩

include h in
theorem freeLeg : Split (exterior (Γ := Γ) (g.X ∪ g.Y) g.Z)
    (exterior g.X g.Y) (exterior g.Y (g.X ∪ g.Z)) := by
  have h₁ := Finset.disjoint_left.mp g.xy
  have h₂ := Finset.disjoint_left.mp g.xz
  have h₃ := Finset.disjoint_left.mp g.yz
  constructor <;> intro b <;> have hb := h b <;>
    simp only [exterior, bridge, IsRegionIncidentEdge, IsRegionBoundaryEdge, Finset.mem_union]
      at hb ⊢ <;> grind

include h in
theorem bridge_iff (b : Edge Γ) : bridge (g.X ∪ g.Y) g.Z b ↔ bridge g.Y g.Z b := by
  have hb := h b
  simp only [bridge, IsRegionIncidentEdge, Finset.mem_union] at hb ⊢
  grind

include h in
theorem exterior_iff (b : Edge Γ) : exterior g.Z (g.X ∪ g.Y) b ↔ exterior g.Z g.Y b := by
  have hb := h b
  simp only [exterior, bridge, IsRegionIncidentEdge, IsRegionBoundaryEdge, Finset.mem_union] at hb ⊢
  grind

variable [DecidableRel Γ.Adj] (A : Tensor Γ d)

/-- The bond from left to middle. -/
abbrev L := Labels A (bridge g.X g.Y)

/-- The bond from middle to right. -/
abbrev R := Labels A (bridge g.Y g.Z)

/-- The exposed boundary of the middle region. -/
abbrev E := Labels A (exterior g.Y (g.X ∪ g.Z))

/-- The remaining boundary of the left region. -/
abbrev U := Labels A (exterior g.X g.Y)

/-- The remaining boundary of the right region. -/
abbrev W := Labels A (exterior g.Z g.Y)

/-- Separate the three parts of the middle boundary. -/
noncomputable def middleBoundary :
    RegionBoundaryConfig A g.Y ≃ g.L A × g.E A × g.R A :=
  ((OpenRegion.second g.xy).equiv A).trans
    (Equiv.prodCongr (Equiv.refl _) (g.rightLeg.equiv A))

/-- The boundary of the first two regions. -/
noncomputable def leftBoundary :
    RegionBoundaryConfig A (g.X ∪ g.Y) ≃ g.U A × g.E A × g.R A :=
  ((OpenRegion.union g.xy).equiv A).trans
    (Equiv.prodCongr (Equiv.refl _) (g.rightLeg.equiv A))

/-- The boundary of the last two regions. -/
noncomputable def rightBoundary :
    RegionBoundaryConfig A (g.Y ∪ g.Z) ≃ g.W A × g.L A × g.E A :=
  ((OpenRegion.union g.yz).equiv A).trans
    ((Equiv.prodCongr (g.leftLeg.equiv A) (Equiv.refl _)).trans (Equiv.prodComm _ _))

private lemma middleBoundary_symm (l : g.L A) (e : g.E A) (r : g.R A) :
    (g.middleBoundary A).symm (l, e, r) =
      ((OpenRegion.first g.yz).equiv A).symm ((g.leftLeg.equiv A).symm (l, e), r) := by
  change ((OpenRegion.second g.xy).equiv A).symm (l, (g.rightLeg.equiv A).symm (e, r)) = _
  funext b
  rcases ((OpenRegion.second g.xy).cover b.val).mp b.property with hl | ht
  · rw [(OpenRegion.second g.xy).first A _ _ hl,
      (OpenRegion.first g.yz).first A _ _ ((g.leftLeg.cover _).mpr (.inl hl)),
      g.leftLeg.first A _ _ hl]
  rcases (g.rightLeg.cover _).mp ht with he | hr
  · rw [(OpenRegion.second g.xy).second A _ _ ht, g.rightLeg.first A _ _ he,
      (OpenRegion.first g.yz).first A _ _ ((g.leftLeg.cover _).mpr (.inr he)),
      g.leftLeg.second A _ _ he]
  · rw [(OpenRegion.second g.xy).second A _ _ ht, g.rightLeg.second A _ _ hr,
      (OpenRegion.first g.yz).second A _ _ hr]

/-- Restrict two equivalent presentations of one edge class to the same labels. -/
def relabel {p q : Edge Γ → Prop} (h : ∀ b, p b ↔ q b) :
    Labels A p ≃ Labels A q where
  toFun x b := x ⟨b.val, (h _).mpr b.property⟩
  invFun y b := y ⟨b.val, (h _).mp b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The boundary of the union when the middle region separates the other two. -/
noncomputable def fullBoundary (h : g.Separates Γ) :
    RegionBoundaryConfig A (g.X ∪ g.Y ∪ g.Z) ≃ g.U A × g.W A × g.E A :=
  ((OpenRegion.union g.disjointXY_Z).equiv A).trans
    ((Equiv.prodCongr ((g.freeLeg h).equiv A) (relabel A (g.exterior_iff h))).trans
      ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))))

private lemma first_symm (i : g.U A) (e : g.E A) (r : g.R A) :
    ((OpenRegion.first g.disjointXY_Z).equiv A).symm
      (((g.freeLeg h).equiv A).symm (i, e), (relabel A (g.bridge_iff h)).symm r) =
      (g.leftBoundary A).symm (i, e, r) := by
  change _ = ((OpenRegion.union g.xy).equiv A).symm (i, (g.rightLeg.equiv A).symm (e, r))
  funext b
  rcases ((OpenRegion.first g.disjointXY_Z).cover b.val).mp b.property with ht | hr
  · rw [(OpenRegion.first g.disjointXY_Z).first A _ _ ht]
    rcases ((g.freeLeg h).cover _).mp ht with hi | he
    · rw [(g.freeLeg h).first A _ _ hi, (OpenRegion.union g.xy).first A _ _ hi]
    · rw [(g.freeLeg h).second A _ _ he,
        (OpenRegion.union g.xy).second A _ _ ((g.rightLeg.cover _).mpr (.inl he)),
        g.rightLeg.first A _ _ he]
  · have hr' := (g.bridge_iff h _).mp hr
    rw [(OpenRegion.first g.disjointXY_Z).second A _ _ hr,
      (OpenRegion.union g.xy).second A _ _ ((g.rightLeg.cover _).mpr (.inr hr')),
      g.rightLeg.second A _ _ hr']
    rfl

private lemma second_symm (r : g.R A) (j : g.W A) :
    ((OpenRegion.second g.disjointXY_Z).equiv A).symm
      ((relabel A (g.bridge_iff h)).symm r, (relabel A (g.exterior_iff h)).symm j) =
      ((OpenRegion.second g.yz).equiv A).symm (r, j) := by
  funext b
  rcases ((OpenRegion.second g.disjointXY_Z).cover b.val).mp b.property with hr | hj
  · rw [(OpenRegion.second g.disjointXY_Z).first A _ _ hr,
      (OpenRegion.second g.yz).first A _ _ ((g.bridge_iff h _).mp hr)]
    rfl
  · rw [(OpenRegion.second g.disjointXY_Z).second A _ _ hj,
      (OpenRegion.second g.yz).second A _ _ ((g.exterior_iff h _).mp hj)]
    rfl

variable [Fintype V]

/-- The open tensor of the left region. -/
noncomputable def leftTensor (i : g.U A)
    (p : RegionPhysicalConfig (d := d) g.X) (l : g.L A) : ℂ :=
  openRegionWeight A g.X (((OpenRegion.first g.xy).equiv A).symm (i, l)) p

/-- The open tensor of the middle region, with the three boundary groups explicit. -/
noncomputable def middleTensor (l : g.L A) (e : g.E A) (r : g.R A)
    (s : RegionPhysicalConfig (d := d) g.Y) : ℂ :=
  openRegionWeight A g.Y ((g.middleBoundary A).symm (l, e, r)) s

/-- The open tensor of the right region. -/
noncomputable def rightTensor (j : g.W A) (r : g.R A)
    (q : RegionPhysicalConfig (d := d) g.Z) : ℂ :=
  openRegionWeight A g.Z (((OpenRegion.second g.yz).equiv A).symm (r, j)) q

theorem leftBoundary_weight (i : g.U A) (e : g.E A) (r : g.R A) (σ : V → Fin d) :
    openRegionWeight A (g.X ∪ g.Y) ((g.leftBoundary A).symm (i, e, r)) (fun w ↦ σ w.val) =
      ∑ l, g.leftTensor A i (fun w ↦ σ w.val) l * g.middleTensor A l e r (fun w ↦ σ w.val) :=
  OpenRegion.openRegionWeight_union A g.xy i ((g.rightLeg.equiv A).symm (e, r))
    (fun w ↦ σ w.val)

theorem rightBoundary_weight (j : g.W A) (l : g.L A) (e : g.E A) (σ : V → Fin d) :
    openRegionWeight A (g.Y ∪ g.Z) ((g.rightBoundary A).symm (j, l, e)) (fun w ↦ σ w.val) =
      ∑ r, g.middleTensor A l e r (fun w ↦ σ w.val) * g.rightTensor A j r (fun w ↦ σ w.val) := by
  simp only [middleTensor, middleBoundary_symm]
  exact OpenRegion.openRegionWeight_union A g.yz ((g.leftLeg.equiv A).symm (l, e)) j
    (fun w ↦ σ w.val)

/-- Contract the two internal interfaces, summing over both sets of shared bonds. -/
theorem fullBoundary_weight (i : g.U A) (j : g.W A) (e : g.E A) (σ : V → Fin d) :
    openRegionWeight A (g.X ∪ g.Y ∪ g.Z)
      ((g.fullBoundary A h).symm (i, j, e)) (fun w ↦ σ w.val) =
      ∑ r, (∑ l, g.leftTensor A i (fun w ↦ σ w.val) l *
        g.middleTensor A l e r (fun w ↦ σ w.val)) * g.rightTensor A j r (fun w ↦ σ w.val) := by
  change openRegionWeight A _ (((OpenRegion.union g.disjointXY_Z).equiv A).symm
    (((g.freeLeg h).equiv A).symm (i, e), (relabel A (g.exterior_iff h)).symm j)) _ = _
  rw [OpenRegion.openRegionWeight_union A g.disjointXY_Z,
    ← Equiv.sum_comp (relabel A (g.bridge_iff h)).symm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [g.first_symm h A, g.second_symm h A]
  exact congrArg (fun z ↦ z * g.rightTensor A j r (fun w ↦ σ w.val))
    (g.leftBoundary_weight A i e r σ)

end Triplet

end TNLean.PEPS.Overlap
