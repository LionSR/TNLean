# Mixed ground-projector area laws for G-injective PEPS

## Scope and input

For a finite tensor network and a cut $A:B$, put $K=\prod_{e\in\partial A}D_e$, where $D_e$ is the edge bond dimension. Let the nonzero ground space $S$ have a basis $\psi_1,\ldots,\psi_r$ of PEPS on this graph, with the given edge dimensions. The basis need not be orthogonal. The state of interest is $\rho=P_S/r$, not the uniform average of the basis vector projectors. Those two operators can differ even if every basis vector is normalized.

The torus ground-space classification of [Schuch, Cirac, and Pérez-García](https://arxiv.org/abs/1001.3807) supplies this input in the settings where the positive plaquette-parent kernel is classified by commuting-pair closures. In TNLean, see [labelled torus parent ground space](../../TNLean/PEPS/ParentHamiltonian/Torus/Labelled/TorusLabelledParentGroundSpace.lean) (which also exports the `w, h ≥ 3` regular and semi-regular specializations) and [labelled nonuniform torus parent classification](../../TNLean/PEPS/ParentHamiltonian/Torus/Labelled/TorusLabelledNonuniformParent.lean). A seam insertion is a linear map on a single virtual edge and can be absorbed at one endpoint without increasing that edge's bond dimension. For fixed $G$, the number of simultaneous conjugacy classes of commuting pairs, hence $r$ under the classification hypotheses, is independent of the torus size. The deductions below do not need a spectral gap once the exact spanning statement is available.

The mixed-projector support, Weyl-twirl domination, finite-graph spanning-family bounds, regular torus strict-interior-rectangle degeneracy-free area law, and exact Gram-inverse projector identities in Sections 2--4 below are formalized in [mixed ground-projector area law](../../TNLean/PEPS/ParentHamiltonian/Torus/MixedGroundProjectorAreaLaw.lean) (blueprint entries in [ch24\_peps\_region\_entanglement\_bound.tex](../../blueprint/src/chapter/ch24_peps_region_entanglement_bound.tex)).

## General cuts: mixed area law from a finite PEPS spanning family

Let $M_i:A\leftarrow B^*$ denote the physical coefficient matrix of $\psi_i$. Exposing the virtual bonds crossing the cut writes this matrix as a sum of at most $K$ rank-one matrices, so $\dim\operatorname{ran}M_i\le K$. This is also the content of the single-vector rank estimate in [regional entanglement bound](../../TNLean/PEPS/ParentHamiltonian/Regular/RegionEntanglementBound.lean). The space $L=\sum_i\operatorname{ran}M_i$ has dimension at most $rK$. Consequently $S\subset L\otimes\mathcal H_B$, so $\operatorname{supp}\rho_A\subset L$. In fact $\operatorname{supp}\rho_A=L$: for any orthonormal basis of $S$, the support of the sum of its positive reductions is the sum of their supports. Changing basis does not change the sum of the cut-matrix ranges. In [mixed ground-projector area law](../../TNLean/PEPS/ParentHamiltonian/Torus/MixedGroundProjectorAreaLaw.lean), this is formalized by `normalizedSubspaceProjector`, `regionCutMatrix`, `normalizedSubspaceProjector_properties`, `range_partialTraceRight_coordinateRangeProjector_eq_iSup_mem`, `range_partialTraceRight_coordinateRangeProjector_eq_iSup_span`, `range_partialTraceRight_regionCut_normalizedSubspaceProjector_eq_iSup`, and `rank_partialTraceRight_regionCut_normalizedSubspaceProjector_le`.

For an arbitrary bipartite density $\rho$ with $s=\operatorname{rank}\rho_A$, let
$$
X=(\rho_A^{-1/2}\otimes I_B)\rho(\rho_A^{-1/2}\otimes I_B)
$$
on $\operatorname{supp}\rho_A\otimes\mathcal H_B$. Twirling its $A$ factor using the $s^2$ Weyl unitaries, including identity, gives $X\le s I_A\otimes\operatorname{Tr}_A X$. Undoing the filter gives $\rho\le\rho_A\otimes Y_B$ for $Y_B=s\operatorname{Tr}_A X$, with $\operatorname{Tr}Y_B=s^2$ (`exists_posSemidef_le_partialTraceRight_kronecker`). Thus the fixed-$A$ max-information in bits (minimum of $\log_2\operatorname{Tr}Y_B$ over positive feasible $Y_B$, formalized as `fixedMarginalMaxInformation`) satisfies
$$
I_{\max}(A:B)_\rho\le2\log_2 s
\le 2\log_2 r+2\sum_{e\in\partial A}\log_2 D_e
$$
(`fixedMarginalMaxInformation_bounds` and `mixedAreaLaw_of_pepsSpanningFamily`). No smoothing is needed. Ordinary $I(A:B)_\rho$ (`bipartiteMutualInformation`) satisfies the same bound in nats by $I(A:B)_\rho\le2S(\rho_A)\le2\log s$ (`bipartiteMutualInformation_bounds` and `mixedAreaLaw_of_pepsSpanningFamily`). Each normalized vector in the entire ground space, including coherent superpositions, has entanglement entropy at most $\log_2 r+\sum_{e\in\partial A}\log_2 D_e$ bits and $\log r+\sum_{e\in\partial A}\log D_e$ nats (`entropy_coherentSuperposition_le_of_pepsSpanningFamily`).

## Regular strict interior rectangles: no degeneracy term

For the uniform regular representation and the strict interior rectangles in [torus sector support](../../TNLean/PEPS/ParentHamiltonian/Torus/TorusSectorSupport.lean), the reduced density of every nonzero coherent sum of commuting closures has support equal to the same regional ground space. Let $b$ be the number of crossing bonds, and take an orthonormal basis of the actual torus parent kernel. Each basis reduction has that support, so their positive average has the very same support. By the regular regional dimension calculation, the rank of the normalized full projector's reduced state is exactly $|G|^{b-1}$, and
$$
I_{\max}(A:B)_{P_S/r}\le2(b-1)\log_2|G|.
$$
This is formalized in `IsGInjective.mixedAreaLaw_torusParentProjector_interior_rectangle` (including exact support $\mathcal G_R$, exact rank $|G|^{2w+2h-1}$, degeneracy-free $I_{\max}$ and $I$ bounds, $S(\rho_R)\le(2w+2h-1)\log|G|$, and $S_0(\rho_R)=(2w+2h-1)\log|G|$, without assuming isometry). This is a rank statement, not equality of the regional density matrices for nonisometric tensors. It does not extend the common-support theorem to wrapping, disconnected, or non-rectangular regions.

## Exact PEPO for the normalized projector

Write $V$ for the matrix of the basis columns and $G_0=V^\dagger V>0$ (`gramMatrix_posDef_of_linearIndependent`). Then $P_S=V G_0^{-1}V^\dagger$ (`coordinateRangeProjector_eq_mul_inv_gram_mul_conjTranspose`), since the right side is a self-adjoint idempotent and acts as identity on the columns, giving the exact outer-product expansion (`normalizedSubspaceProjector_eq_sum_inv_gram_vecMulVec`, specialized to a linearly independent PEPS basis in `normalizedSubspaceProjector_pepsBasis_eq_sum_inv_gram`)
$$
 \rho=\frac{1}{r}\sum_{i,j=1}^r (G_0^{-1})_{ij}\,|\psi_i\rangle\langle\psi_j|.
$$
For a connected graph, one can further realize this expansion as an explicit PEPO by using a spanning tree to copy a shared label $(i,j)$ to the vertices, conditioning the ordinary ket--bra double tensor on $(i,j)$ at each site, and placing $(G_0^{-1})_{ij}/r$ at one vertex; the resulting edge dimensions are at most $r^2D_e^2$ on the tree and $D_e^2$ elsewhere. This is a representation statement rather than a bound on the complexity or conditioning of contraction or Gram inversion.

## What this leaves to prove

The mixed-projector support, Weyl-twirl domination, max-information and mutual-information area laws, coherent-superposition entropy bound, regular strict-interior-rectangle degeneracy-free area law, and exact Gram-inverse / outer-product identities above are now formalized in [mixed ground-projector area law](../../TNLean/PEPS/ParentHamiltonian/Torus/MixedGroundProjectorAreaLaw.lean). They use no architecture changes and do not establish a new spectral gap. Two targets remain open: (1) formalizing the explicit spanning-tree PEPO tensor contraction with tree-edge bond dimension at most $r^2 D_e^2$ on connected graphs; and (2) a quantitative comparison of sector-resolved boundary Gram operators for nonisometric deformations on growing rectangles, strong enough for an approximate factorization or local-indistinguishability estimate (exact support does not control the spectrum within that support). Existing sufficient [boundary factorization criteria](https://arxiv.org/abs/1709.07691) and their use for [noninjective quantum-double tensor networks](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/thermalization-in-kitaevs-quantum-double-models-via-tensor-network-techniques/BE8F805A24295583158CDE839AF8901B) are distinct from deriving such an estimate for a given general deformation.
