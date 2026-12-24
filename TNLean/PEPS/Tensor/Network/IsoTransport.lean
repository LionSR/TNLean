/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.Network.Defs
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Transport of PEPS tensors along a graph isomorphism

A graph isomorphism `φ : G ≃g G'` carries the combinatorial data of a PEPS on `G`
to a PEPS on `G'`: each edge maps to an edge (`Edge.map`), each edge incident to
`v` maps to an edge incident to `φ v` (`IncidentEdge.equiv`), both in
`TNLean/PEPS/Graph/Region/EdgeMapSubgraph.lean`, and a tensor `A` on
`G` transports to a tensor `A.transport φ` on `G'` whose bond dimensions and
components are those of `A` reindexed by `φ` (`Tensor.transport`). Transport
turns the state coefficient into the precomposed coefficient
(`stateCoeff_transport`), so it preserves `SameState`.

This is the geometric input to translation invariance: a tensor on the torus is
translation invariant when it is fixed by the transport along every translation
automorphism (`TNLean/PEPS/Tensor/Torus/TorusTranslationInvariant.lean`). Here the
construction is stated for a general isomorphism so the edge action, the
incident-edge correspondence, and the coefficient identity are available once and
specialized to the torus translations.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled
  pair states generating the same state*, arXiv:1804.04964, Section 3, proof of
  Theorem 3, lines 1407--1572 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators

namespace TNLean
namespace PEPS

variable {V W : Type*} [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
  {G : SimpleGraph V} {G' : SimpleGraph W} {d : ℕ}

/-! ### Transport of a tensor along a graph isomorphism -/

variable [DecidableRel G.Adj] [DecidableRel G'.Adj]

/-- Transport of a PEPS tensor along the graph isomorphism `φ : G ≃g G'`.  Its bond
dimension at an edge `e'` of `G'` is the bond dimension of `A` at the preimage edge
`Edge.map φ.symm e'`, and its component at a vertex `w` is the component of `A` at
`φ.symm w`, with the incident virtual indices supplied through the edge action.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1407--1572 of
`Papers/1804.04964/paper_normal.tex`, where the translationally invariant theorem
places one tensor at every site, i.e. the tensor is fixed by transport along every
translation. -/
noncomputable def Tensor.transport (A : Tensor G d) (φ : G ≃g G') : Tensor G' d where
  bondDim e' := A.bondDim (ManyBody.Edge.map φ.symm e')
  component w η' p :=
    A.component (φ.symm w)
      (fun ie : IncidentEdge G (φ.symm w) =>
        finCongr
          (show A.bondDim (ManyBody.Edge.map φ.symm (IncidentEdge.toSymm φ w ie).val) =
              A.bondDim ie.val by
            simp only [IncidentEdge.toSymm_coe, ManyBody.Edge.map_symm_map])
          (η' (IncidentEdge.toSymm φ w ie))) p

omit [Fintype V] [Fintype W] in
@[simp] theorem Tensor.transport_bondDim (A : Tensor G d) (φ : G ≃g G') (e' : Edge G') :
    (A.transport φ).bondDim e' = A.bondDim (ManyBody.Edge.map φ.symm e') :=
  rfl

omit [Fintype V] [Fintype W] in
/-- Successive transports of a tensor agree with transport by the composite graph
isomorphism. The incident-edge indices and their bond-dimension casts compose as well.

Source: arXiv:1804.04964, the geometric relabelling in the proof of Theorem 3,
lines 1407--1572 of `Papers/1804.04964/paper_normal.tex`. -/
theorem Tensor.transport_trans {Z : Type*} [LinearOrder Z] {G'' : SimpleGraph Z}
    [DecidableRel G''.Adj] (A : Tensor G d) (φ : G ≃g G') (ψ : G' ≃g G'') :
    (A.transport φ).transport ψ = A.transport (φ.trans ψ) := by
  have hmap (e : Edge G'') : ManyBody.Edge.map (φ.trans ψ).symm e =
      ManyBody.Edge.map φ.symm (ManyBody.Edge.map ψ.symm e) :=
    (ManyBody.Edge.map_trans ψ.symm φ.symm e).symm
  have hFamily (z : Z) :
      (fun ie : IncidentEdge G'' z => Fin
          (A.bondDim (ManyBody.Edge.map φ.symm (ManyBody.Edge.map ψ.symm ie.val)))) =
      (fun ie : IncidentEdge G'' z => Fin
          (A.bondDim (ManyBody.Edge.map (φ.trans ψ).symm ie.val))) := by
    funext ie
    exact congrArg (fun e => Fin (A.bondDim e)) (hmap ie.val).symm
  unfold Tensor.transport
  rw [Tensor.mk.injEq]
  constructor
  · funext e
    exact congrArg A.bondDim (ManyBody.Edge.map_trans ψ.symm φ.symm e)
  · congr! 3
    all_goals subst_vars
    · rename_i z
      exact congrArg (fun F : IncidentEdge G'' z → Type => ∀ ie, F ie) (hFamily z)
    · rename_i z η₁ p η₂ hη
      have hApp {F H : IncidentEdge G'' z → Type} (hFH : F = H)
          {f : ∀ i, F i} {g : ∀ i, H i} (hfg : HEq f g) (i : IncidentEdge G'' z) :
          HEq (f i) (g i) := by
        subst H
        exact heq_of_eq (congrFun (eq_of_heq hfg) i)
      change A.component (φ.symm (ψ.symm z)) _ p = A.component (φ.symm (ψ.symm z)) _ p
      congr 1
      funext ie
      apply Fin.ext
      simp only [finCongr_apply, Fin.val_cast]
      have hIE : IncidentEdge.toSymm ψ z (IncidentEdge.toSymm φ (ψ.symm z) ie) =
          IncidentEdge.toSymm (φ.trans ψ) z ie := by
        apply Subtype.ext
        exact ManyBody.Edge.map_trans φ ψ ie.val
      rw [hIE]
      exact Fin.val_eq_val_of_heq (hApp (hFamily z) (f := η₁) (g := η₂) hη _)

omit [Fintype V] [Fintype W] in
/-- Pull a virtual configuration incident to `w` back to the incident edges at
`φ.symm w`.  This is the reindexing appearing in `Tensor.transport`. -/
noncomputable def localVirtualConfigPullback (A : Tensor G d) (φ : G ≃g G') (w : W)
    (η' : (ie' : IncidentEdge G' w) → Fin ((A.transport φ).bondDim ie'.val))
    (ie : IncidentEdge G (φ.symm w)) : Fin (A.bondDim ie.val) :=
  finCongr
    (show A.bondDim (ManyBody.Edge.map φ.symm (IncidentEdge.toSymm φ w ie).val) =
        A.bondDim ie.val by
      simp only [IncidentEdge.toSymm_coe, ManyBody.Edge.map_symm_map])
    (η' (IncidentEdge.toSymm φ w ie))

omit [Fintype V] [Fintype W] in
/-- Pullback of local virtual configurations through a graph isomorphism is
injective: every target incident edge has a unique source incident edge. -/
theorem localVirtualConfigPullback_injective (A : Tensor G d) (φ : G ≃g G') (w : W) :
    Function.Injective (localVirtualConfigPullback A φ w) := by
  intro η' ξ' h
  funext ie'
  obtain ⟨ie, rfl⟩ := IncidentEdge.toSymm_surjective φ w ie'
  have hval := congrArg Fin.val (congrFun h ie)
  change (η' (IncidentEdge.toSymm φ w ie)).val =
    (ξ' (IncidentEdge.toSymm φ w ie)).val at hval
  exact Fin.ext hval

omit [Fintype V] [Fintype W] in
/-- Transporting a tensor reindexes, but does not change, each local family of
physical vectors. -/
theorem Tensor.transport_component_localVirtualConfigPullback
    (A : Tensor G d) (φ : G ≃g G') (w : W)
    (η' : (ie' : IncidentEdge G' w) → Fin ((A.transport φ).bondDim ie'.val)) :
    (A.transport φ).component w η' =
      A.component (φ.symm w) (localVirtualConfigPullback A φ w η') := by
  rfl

omit [Fintype V] [Fintype W] in
/-- Vertex injectivity is invariant under transport along a graph isomorphism.
The local virtual configurations are only reindexed by the induced bijection on
incident edges.

Source: arXiv:1804.04964, Applications section, lines 1807--1842 of
`Papers/1804.04964/paper_normal.tex`, where the injective MPS is compared with
its one-site cyclic translate through the injective Fundamental Theorem. -/
theorem IsVertexInjective.transport {A : Tensor G d} (hA : IsVertexInjective A)
    (φ : G ≃g G') : IsVertexInjective (A.transport φ) := by
  intro w
  have h := (hA (φ.symm w)).comp (localVirtualConfigPullback A φ w)
    (localVirtualConfigPullback_injective A φ w)
  have heq : A.component (φ.symm w) ∘ localVirtualConfigPullback A φ w =
      (A.transport φ).component w := by
    funext η'
    exact (Tensor.transport_component_localVirtualConfigPullback A φ w η').symm
  rw [heq] at h
  exact h

omit [Fintype V] [Fintype W] in
/-- An injective PEPS tensor stays injective under transport along a graph
isomorphism: vertex injectivity transports, and the bond dimensions are only
reindexed by the edge action of the isomorphism.

Source: arXiv:1804.04964, Applications section, lines 1807--1842 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem Tensor.IsInjective.transport {A : Tensor G d} (hA : A.IsInjective)
    (φ : G ≃g G') : (A.transport φ).IsInjective :=
  ⟨hA.isVertexInjective.transport φ, fun e' => hA.bondDim_pos (ManyBody.Edge.map φ.symm e')⟩

/-- The virtual configurations of `A.transport φ` correspond to those of `A` by the
edge action of `φ`: a configuration on the edges of `G'` is the same data as a
configuration on the edges of `G`, since the edges and their bond dimensions are
carried across by `φ`.  Concretely `(vcEquiv A φ).symm η e' = η (Edge.map φ.symm e')`. -/
noncomputable def vcEquiv (A : Tensor G d) (φ : G ≃g G') :
    VirtualConfig (A.transport φ) ≃ VirtualConfig A :=
  Equiv.piCongrLeft (fun e : Edge G => Fin (A.bondDim e)) (ManyBody.Edge.equiv φ.symm)

omit [Fintype V] [Fintype W] in
@[simp] theorem vcEquiv_symm_apply (A : Tensor G d) (φ : G ≃g G')
    (η : VirtualConfig A) (e' : Edge G') :
    (vcEquiv A φ).symm η e' = η (ManyBody.Edge.map φ.symm e') :=
  Equiv.piCongrLeft_symm_apply (fun e : Edge G => Fin (A.bondDim e))
      (ManyBody.Edge.equiv φ.symm) η e'

omit [Fintype V] [Fintype W] in
/-- The virtual index that the transported configuration `(vcEquiv A φ).symm η`
supplies on the edge `e'` over `e0 := Edge.map φ.symm e'` is, up to the bond-dimension
reindexing, the original index `η e0`.  This is the bond-level content of the edge
action: pushing a configuration forward and reading it back recovers the original
indices.  It is the per-edge identity behind `stateCoeff_transport`. -/
theorem finCongr_vcEquiv_symm (A : Tensor G d) (φ : G ≃g G') (η : VirtualConfig A)
    (e' : Edge G') (e0 : Edge G) (he : ManyBody.Edge.map φ.symm e' = e0)
    (h : A.bondDim (ManyBody.Edge.map φ.symm e') = A.bondDim e0) :
    finCongr h (((vcEquiv A φ).symm η) e') = η e0 := by
  subst he
  rw [vcEquiv_symm_apply]
  simp

/-! ### The state coefficient of a transported tensor -/

omit [Fintype V] [Fintype W] in
/-- The component of `A.transport φ` at a vertex `w`, evaluated on the virtual
indices coming from `(vcEquiv A φ).symm η`, equals the component of `A` at the
preimage vertex `φ.symm w` evaluated on `η`.  This is the per-vertex matching used
in `stateCoeff_transport`. -/
theorem transport_component_vcEquiv (A : Tensor G d) (φ : G ≃g G') (η : VirtualConfig A)
    (σ : W → Fin d) (w : W) :
    (A.transport φ).component w (fun ie' : IncidentEdge G' w => ((vcEquiv A φ).symm η) ie'.val)
        (σ w)
      = A.component (φ.symm w) (fun ie => η ie.val) (σ w) := by
  change A.component (φ.symm w)
      (fun ie : IncidentEdge G (φ.symm w) =>
        finCongr _ (((vcEquiv A φ).symm η) (IncidentEdge.toSymm φ w ie).val)) (σ w)
    = A.component (φ.symm w) (fun ie => η ie.val) (σ w)
  congr 1
  funext ie
  exact finCongr_vcEquiv_symm A φ η (IncidentEdge.toSymm φ w ie).val ie.val (by
    rw [IncidentEdge.toSymm_coe, ManyBody.Edge.map_symm_map]) _

/-- **Transport of the state coefficient.**

The state coefficient of the transported tensor `A.transport φ` at a physical
configuration `σ` on the vertices of `G'` equals the state coefficient of `A` at
the precomposed configuration `σ ∘ φ` on the vertices of `G`.  Transport reindexes
the virtual configurations by the edge action and the vertices by `φ`, leaving the
contracted coefficient unchanged up to this relabelling.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1407--1572 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem stateCoeff_transport (A : Tensor G d) (φ : G ≃g G') (σ : W → Fin d) :
    stateCoeff (A.transport φ) σ = stateCoeff A (fun v => σ (φ v)) := by
  unfold stateCoeff
  rw [← Equiv.sum_comp (vcEquiv A φ).symm
        (fun η' => ∏ w : W, (A.transport φ).component w (fun ie => η' ie.val) (σ w))]
  apply Finset.sum_congr rfl
  intro η _
  simp only
  rw [Finset.prod_congr rfl (fun w _ => transport_component_vcEquiv A φ η σ w)]
  rw [← Equiv.prod_comp φ.toEquiv (fun w => A.component (φ.symm w) (fun ie => η ie.val) (σ w))]
  apply Finset.prod_congr rfl
  intro v _
  simp only [RelIso.coe_fn_toEquiv]
  rw [φ.symm_apply_apply]

/-- Transport preserves `SameState`: if `A` and `B` agree on all state
coefficients, so do `A.transport φ` and `B.transport φ`.  Each side's coefficient
is the corresponding coefficient of `A` (respectively `B`) at the precomposed
configuration, which agree by hypothesis.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1407--1572 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem SameState.transport {A B : Tensor G d} (φ : G ≃g G') (h : SameState A B) :
    SameState (A.transport φ) (B.transport φ) := by
  intro σ
  rw [stateCoeff_transport, stateCoeff_transport]
  exact h _

end PEPS
end TNLean
