# Simplification of the fundamental theorem

Date: 2027-01-02.

## Normal tensors as the case of period one

A normal tensor is an irreducible tensor of spectral radius one and period one, so the theorem for
bases of normal tensors (arXiv:1606.00608, Theorem 2.10, Corollaries 2.11 and A.6) is the theorem
for irreducible forms (arXiv:1708.00029, Theorems 3.4 and 3.8) with all periods equal to one. The
separate comparison of coefficients, copy weights and global gauges for normal tensors is gone.
Similarities between tensors of different bond dimension are stated by `ScalarGaugeEquiv` and
`UnitaryScalarGaugeEquiv` instead of identifications of the dimensions.

| Removed | Replacement |
|---|---|
| `MPSTensor.SectorDecomposition.coeff_eq_of_sameMPV_of_matched_basis` | `MPSTensor.SectorDecomposition.exists_forall_coeff_eq_of_matched_basis` |
| `MPSTensor.single_length_coeff_identity_of_linearIndependent` | the same |
| `MPSTensor.coeff_identity_via_matched_mpv_phase`, `..._proportional` | the same |
| `MPSTensor.exists_copyEquiv_of_coeff_identity` | `MPSTensor.matched_sector_weight_equiv` |
| `MPSTensor.ft_sector_data_of_isBNTSectorPresentation` | `MPSTensor.fundamentalTheorem_equal_of_isBNTSectorPresentation` |
| `MPSTensor.ft_sector_bnt_proportional_global_gauge_of_coeff_identity` | none; a conditional statement that is not in the source |
| `MPSTensor.gaugeEquiv_of_coisometry_of_conj_cast` | `MPSTensor.GaugeEquiv.of_coisometry_reconstruction` |
| `MPTensor.CanonicalFormData.fundamentalTheorem_equal_ambient_canonicalForm` | `MPTensor.CanonicalFormData.gaugeEquiv_of_sameMPV₂Pos`, without the hypotheses `A ≠ 0`, `B ≠ 0` |
| `MPSTensor.exists_rectangular_conj_of_cast`, `MPSTensor.exists_cast_conj_of_rectangular` | none needed |
| `MPSTensor.SectorDecomposition.exists_conj_toTensor_of_matched_weights` | `MPSTensor.SectorDecomposition.exists_conj_toTensor_of_matched` |
| `MPSTensor.exists_isLeftCanonicalBNTPresentation_exact_of_normalTensor_blocks`, `MPTensor.CanonicalFormData.exists_isLeftCanonicalBNTPresentation`, `..._exact`, `MPTensor.CanonicalFormData.r_pos_of_ne_zero` | none; used only by the removed ambient theorem |
| `MPSTensor.norm_scale_eq_one_of_normalized_matched_weights` | part of `MPSTensor.normalized_bnt_geometric_proportional_comparison` |
| `MPSTensor.sameMPV₂Pos_of_forall_le_length_trace_evalWord_eq` | `MPSTensor.sameMPV₂Pos_of_eventually_mpv_eq` |
