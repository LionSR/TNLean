# One statement for completed and pre-charge scanner statuses

The scanner of the two-dimensional area law (`TNLean/PEPS/AreaLaw/Scanner/`) considers the partition
of a band after `k` fill–charge pairs, and the partition after the next fill and before its charge.
Every estimate on a single partition was stated and proved for each of the two. The estimates use
only three properties, which `CollarScan.IsBandStatus` records: initial assignments persist, an
unassigned site is not behind the nominal front, and an assigned site leads it by at most `D + r₀`.
`isBandStatus_state` and `isBandStatus_oldChargeState` prove them for the two partitions, with `k`
and `k + 1` consumed fills. No conclusion was weakened and no hypothesis was added.

In the table, names are in `TNLean.PEPS.AreaLaw.Scan.CollarScan`, and `(state\|old)_x` stands for the
two former theorems; `old` was spelled `oldChargeState` in some of them.

| Removed | Replacement |
|---------|-------------|
| `oldChargeState_of_initial_assigned`, `bandState_front_le` | `IsBandStatus.initial`, `IsBandStatus.front_le` |
| `(state\|old)_near_middle_subset_later_near`, `state_near_middle_subset_later_old_near`, `old_near_middle_subset_later_state_near` | `IsBandStatus.near_middle_subset_later_near` |
| `(state\|old)_depth_bounds`, `initialPartition_depth_bounds` | `IsBandStatus.depth_bounds` |
| `mem_truncationSet_of_not_far`, `(state\|old)_far_compl_subset_truncationSet`, `(state\|old)_near_subset_truncationSet`, `middle_subset_truncationSet` | `IsBandStatus.mem_truncationSet` |
| `ball_subset_of_oldChargeState_middle_planeDomainGraph` | `IsBandStatus.ball_subset` |
| `designatedSupport_eq_ball_of_(state\|old)_not_constant` | `IsBandStatus.designatedSupport_eq_ball_of_not_constant` |
| `designatedSupport_eq_ball_of_split`, `designatedSupport_eq_ball_of_state_split`, `designatedSupport_eq_ball_of_incidence` | `IsBandStatus.designatedSupport_eq_ball` |
| `card_designatedSupport_le_of_(state\|old)_split_planeDomainGraph` | `IsBandStatus.designatedSupport_eq_ball` with `card_ball_le_planeDomainGraph` |
| `log_designatedSupport_dimension_le_of_(state\|old)_(split\|not_constant)_planeDomainGraph` | `IsBandStatus.log_designatedSupport_dimension_le` |
| `(state\|old)_split_anchor_bounds`, `(state\|old)_split_anchor_bounds_planeDomainGraph` | `IsBandStatus.split_anchor_bounds` |
| `(state\|old)_designated_split_dilution_planeDomainGraph` | `designated_split_dilution_planeDomainGraph` |
| `sum_card_(state\|old)_designatedSplitIncidence_le_planeDomainGraph` | `sum_card_designatedSplitIncidence_le_planeDomainGraph` |
| `(state\|old)_designatedSupport_not_near_far_planeDomainGraph` | `IsBandStatus.designatedSupport_not_near_far` |
| `(state\|old)_ball_other_band_initial_part` | `IsBandStatus.ball_other_band_initial_part` |
| `(state\|old)_designatedSplitIncidence_unique_planeDomainGraph`, `(state\|old)_designatedSplitIncidence_isTerminalSplit_planeDomainGraph`, `(state\|old)_designatedSupport_classification_planeDomainGraph` | the same names without the prefix |
| `(state\|old)_target_subset_receiving_near`, `(state\|old)_receiving_regions` | `IsBandStatus.target_subset_receiving_near`, `IsBandStatus.receiving_regions` |
| `(state\|old)_prefix_sandwich`, `(state\|old)_prefix_approximation_planeDomainGraph`, `(state\|old)_cut_bounds_planeDomainGraph` | `IsBandStatus.prefix_sandwich`, `IsBandStatus.prefix_approximation`, `IsBandStatus.cut_bounds` |
