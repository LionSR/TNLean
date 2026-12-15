# Audit Note: Wave T-6c — Regular Two-by-Two Ambient Unitary Unification (`PEPS/ParentHamiltonian/Reblocking/`)

- **Date:** 2026-12-15
- **Scope:** `TNLean/PEPS/ParentHamiltonian/Reblocking/` and `TNLean/PEPS/ParentHamiltonian/Torus/Labelled/TorusLabelledParentGroundSpace.lean`
- **Reason:** Eliminate the superseded `r = 1` parallel regular two-by-two ambient unitary stack (`RegularTwoByTwoAmbientUnitary`, `RegularTwoByTwoOpenBoundaryUnitary`, `RegularTwoByTwoCylinderUnitary` — 2,362 LOC across 3 files) onto the canonical arbitrary-multiplicity `r ≥ 1` stack (`MultiplicityRegularTwoByTwoUnitary`, `MultiplicityRegularTwoByTwoGeometries`) and shared pure-geometry/Hilbert-space infrastructure (`TwoByTwoTilingGeometry`), with no deprecated pass-through aliases (per `CLAUDE.md` and `docs/project_conventions.md`).

## Summary of Structural Changes

### Deleted Modules (3 files, −2,362 LOC)
- `TNLean/PEPS/ParentHamiltonian/Reblocking/RegularTwoByTwoAmbientUnitary.lean` (−921 LOC)
- `TNLean/PEPS/ParentHamiltonian/Reblocking/RegularTwoByTwoOpenBoundaryUnitary.lean` (−940 LOC)
- `TNLean/PEPS/ParentHamiltonian/Reblocking/RegularTwoByTwoCylinderUnitary.lean` (−501 LOC)

### Created Module (1 file)
- `TNLean/PEPS/ParentHamiltonian/Reblocking/TwoByTwoTilingGeometry.lean`: pure representation-independent Hilbert-space projector helpers, unified depth-1 blockwise ambient unitaries (`twoByTwoDepthOne*`, `openNetAmbientMatrix`, `openNetRenormUnitary`), and four-valent tiling geometries (torus, open rectangle, twisted cylinder).

### Relocated Declarations (Preserving Exact Mathematical Content)
- `ker_toEuclideanLin_eq_ker_mulVecLin`, `ker_torusLabelledPlaquetteHamiltonian_of_isSemiRegular` → `TNLean/PEPS/ParentHamiltonian/Torus/Labelled/TorusLabelledParentGroundSpace.lean`.
- `torusSurplusFinFourEquiv`, `twoByTwoAncillaEmbedMatrix` → `TNLean/PEPS/ParentHamiltonian/Reblocking/RegularTwoByTwoAncillaHamiltonian.lean`.
- `toEuclideanLin_conjTranspose_of_isometryEquiv`, `physicalStateProductRight`, `physicalStateProductRightIsometry`, `inner_physicalStateProduct`, `starProjection_map_physicalStateProductRight`, `toMatrix_starProjection_map_physicalStateProductRight`, `submoduleIsometryEquiv`, `unitary_conjugate_kernel_and_projector`, `physicalSubspaceProduct`, `physicalSubspaceProduct_span_range`, `finrank_physicalSubspaceProduct`, `twoByTwoBlockSplitEquiv`, `openLegConfig`, `openNetPhysEquiv`, `openNetBondPackEquiv`, `twoByTwoDepthOneSplitEquiv`, `piKronecker_mem_unitaryGroup`, `twoByTwoDepthOneAmbientMatrix`, `twoByTwoDepthOneAmbientMatrix_mem_unitaryGroup`, `onSiteUnitary`, `twoByTwoDepthOneRenormUnitary`, `twoByTwoDepthOneRenormMatrix`, `twoByTwoDepthOneRenormMatrix_isUnitaryBetween`, `twoByTwoDepthOneRenormMatrix_apply`, `openNetAmbientMatrix`, `openNetAmbientMatrix_mem_unitaryGroup`, `openNetRenormUnitary`, `openNetRenormUnitary_apply`, `doubleCoord_sub1`, `doubleCoord_sub0`, `multRegTorusLegEquiv`, `torusClosedTwist`, `torusFineBondEquiv`, `OpenRectVertex`, `OpenRectInteriorBond`, `OpenRectBoundary`, `openRectTilingEquiv`, `openRectLegEquiv`, `openRectFineBoundaryEquiv`, `openRectFineBondEquiv`, `CylVertex`, `CylInteriorBond`, `CylBoundary`, `cylTilingEquiv`, `cylLegEquiv`, `cylFineBoundaryEquiv`, `cylFineBondEquiv`, `cylTwist` → `TNLean/PEPS/ParentHamiltonian/Reblocking/TwoByTwoTilingGeometry.lean`.
- `twoByTwoEmbeddedBellState`, `norm_twoByTwoEmbeddedBellState`, `regularFourLegSurplusAncillaEmb` → `TNLean/PEPS/ParentHamiltonian/Reblocking/MultiplicityRegularTwoByTwoUnitary.lean` (backed directly on `r = 1` multiplicity-regular definitions via `multRegOneEquiv`, `multRegOneSite`, `multRegOneEmb`).
- `twoByTwoEmbeddedSurplusMatrix`, `openRectEmbeddedAncillaState`, `cylEmbeddedAncillaState` → `TNLean/PEPS/ParentHamiltonian/Reblocking/RegularTwoByTwoInhomogeneousUnitary.lean`.

### Retired `r = 1` Duplicate Declarations and Canonical `r ≥ 1` Replacements
| Retired `r = 1` Declaration | Canonical `r ≥ 1` Replacement |
|---|---|
| `IsGIsometric.card_regularFourLeg_le`, `card_surplus_le_ancilla` | `IsGIsometric.card_multRegFourLeg_le`, `card_multRegSurplus_le_ancilla` |
| `twoByTwoBlockMatrix`, `exists_localTwoByTwoAmbientUnitary` | `multRegTwoByTwoBlockMatrix`, `exists_localMultRegTwoByTwoAmbientUnitary` |
| `twoByTwoTorusSplitEquiv`, `twoByTwoTorusSplitIsometry` | `twoByTwoDepthOneSplitEquiv` + `LinearIsometryEquiv.piLpCongrLeft` |
| `twoByTwoAmbientTorusMatrix{,_mem_unitaryGroup}`, `twoByTwoAmbientTorusUnitary`, `twoByTwoRenormUnitary{,_apply}`, `twoByTwoRenormMatrix{,_isUnitaryBetween}` | `openNetAmbientMatrix{,_mem_unitaryGroup}`, `openNetRenormUnitary{,_apply}`, `twoByTwoDepthOneRenormMatrix{,_isUnitaryBetween}` |
| `twoByTwoAmbientScale{,_pos,_eq_pow}`, `twoByTwoRenormUnitary_closure`, `exists_regularTwoByTwoAmbientUnitary_{twisted,untwisted}` | `multRegOpenNetScale{,_pos}`, `multRegTwoByTwoRenormUnitary_torus`, `exists_multRegTwoByTwoAmbientUnitary_torus` |
| `exists_regularTwoByTwoAmbientUnitary_{parentGroundSpace,plaquetteProjectorGroundSpace}` | `exists_multRegTwoByTwoAmbientUnitary_{parentGroundSpace,plaquetteProjectorGroundSpace}` (upgraded to full PSD/kernel/normalized-closure conjugation for all `r ≥ 1`) |
| `openNetState`, `openNetBlockedState`, `openNetEmbeddedAncilla{,_inner}`, `openNetScale`, `openNetRenormUnitary_blocked`, `openNetFine_eq_blocked_of_legs`, `openNet_subgroup_gram_dim`, `openNet_subspace_map` | `multRegOpenNetState`, `multRegOpenNetEmbeddedAncilla{,_inner}`, `multRegOpenNetScale`, `multRegOpenNet_renorm`, `multRegOpenNet_subgroup_gram_dim`, `multRegOpenNet_subspace_map` (generalized to all `r ≥ 1`) |
| `openRect{RegularState,FineState,TwoByTwoAmbientMatrix*,TwoByTwoRenormUnitary*,TwoByTwoScale*,BoundaryImage}`, `inner/orthonormal_openRectEmbeddedAncillaState`, `finrank_openRectBoundaryImage`, `exists_regularTwoByTwoOpenRectAmbientUnitary_subspace` | `multRegOpenRect_renorm`, `multRegOpenRectBoundaryImage`, `finrank_multRegOpenRectBoundaryImage`, `exists_multRegTwoByTwoAmbientUnitary_openRect` (upgraded with full subspace factorization for all `r ≥ 1`) |
| `cyl{RegularState,FineState,TwoByTwoAmbientMatrix*,TwoByTwoRenormUnitary*,TwoByTwoScale*,BoundaryImage}`, `inner/orthonormal_cylEmbeddedAncillaState`, `finrank_cylBoundaryImage_{mul_centralizer,one}`, `exists_regularTwoByTwoCylinderAmbientUnitary` | `multRegCyl_renorm`, `multRegCylBoundaryImage`, `finrank_multRegCylBoundaryImage_{mul_centralizer,one}`, `exists_multRegTwoByTwoAmbientUnitary_cylinder` (upgraded with non-abelian centralizer law & full subspace factorization for all `r ≥ 1`) |
