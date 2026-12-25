# Scanner estimates: one statement each, with the explicit threshold

Eight estimates of `TNLean/PEPS/AreaLaw/` stood twice: once with an explicit threshold or constant,
and once for all sufficiently large `n`, or with an unnamed constant. The second form followed
from the first in one line and had one use. It is removed, and its use now takes the explicit form.
The statements of the results that used them, `exists_sourceTarget_selected_actualCharge_source_density_energy`
and `eventually_historyProperties`, are unchanged.

| Removed | Now |
|---|---|
| `eventually_abs_regionEntropy_sub_le_of_truncation` | `abs_regionEntropy_sub_le_of_truncationEntropyThreshold_le` |
| `eventually_scaleFacts` | `scaleFacts_of_scaleFactsThreshold_le` |
| `eventually_one_le_roundedLogRadius` | `one_le_roundedLogRadius_of_two_le` |
| `eventually_const_mul_roundedLogRadius_le_rpow` | `const_mul_roundedLogRadius_pow_le_rpow_of_threshold_le` with `j = 1` |
| `eventually_split_counting_scale_separation` | `split_counting_scale_separation_of_threshold_le` |
| `ScannerExponents.exists_rounded_admissibility` | `ScannerExponents.rounded_admissibility_of_threshold_le` |
| `exists_transport_coefficients_log_bound` | `transport_coefficients_log_bound` |
| `exists_pos_radius_smallness_threshold` | `mul_transportLogDimBound_le_of_radius_small` |
