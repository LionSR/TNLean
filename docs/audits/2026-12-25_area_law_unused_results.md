# Unused results in the area-law and approximation chapters

The following results of Chapter 24 were used by no other result, in Lean or in the blueprint, and
are not statements of the cited manuscripts. Their blueprint entries are removed. Where the Lean
theorem belongs to this repository it is removed too; the declarations of QICLean remain there.

Removed from this repository:

| Declaration | Remark |
|-------------|--------|
| `TNLean.PEPS.AreaLaw.Geometry.cellFanRun_all_equal` | the run of a fan of one color; five private lemmas on the perimeter of the fan served only it |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.source_actualScan_suppliedPrevector_endpoint_budget_of_threshold_le` | the selection theorem applies `eventually_actualScan_suppliedPrevector_endpoint_budget` directly |
| `TNLean.PEPS.AreaLaw.exists_regionEntropy_safe_rect_le_rpow` | restates `exists_boxEntropy_le_rpow` (Proposition 3.3) through `regionEntropy_le_boxEntropy`; the form for real clearance is `exists_regionEntropy_safe_rect_le_boxError` |
| `TNLean.Network.card_distributedLinkParties` | restates `card_gateLinkParties` |
| `TNLean.PEPS.AreaLaw.Scan.continuityCost_le_of_continuityCostThreshold_le` | the case of coefficient one; its proof is now part of `continuityCost_le_of_fixed_coefficient_of_threshold_le`, its only use |

Blueprint entries removed for declarations of QICLean: the weight-four rough remainder limit, the
quadratic volume of the compact collar, the two reductions from birth-target and neighborhood
information to boundary entropy, the clipping of a unit segment, the accuracy of approximate
original gates at a real power, the counts of source endpoints, corrected parties and touching
gates with their definitions, the retained norm of the protocol, the absolute continuity of the
logarithmic patch minimum (its Lipschitz bound stays), and the regional coordinate isometries.
