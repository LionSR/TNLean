# One-dimensional area law and matrix product state approximation

This document records the Lean statements of the one-dimensional specialization
of the September 24, 2026 manuscripts *A two-dimensional area law from a global
spectral gap* and *Polynomial PEPS approximation of gapped square-grid ground
states*, following the companion note
[`one_dimensional_area_law_and_mps`](https://github.com/LionSR/gapped-2d-notes/tree/main/one_dimensional_area_law_and_mps)
(Theorems A and B there). The modules live in `TNLean/MPS/AreaLaw/` and
the blueprint chapters are `blueprint/src/chapter/ch35_one_dimensional_preliminaries.tex`
(chains and local Hamiltonians), `ch35_one_dimensional_open_mps.tex` (open-boundary
matrix product states and sequential truncation), `ch35_one_dimensional_chain.tex`
(Theorems A and B) and `ch35_one_dimensional_protocol.tex` (the second proof of
Theorem B by the preparation protocol).

The model is stated natively on the chain of `L` sites (`Fin L`), with local
dimension `q`, supports of range `R` (nonempty sets of sites of diameter at most
`R`), one Hermitian term of norm at most `J` per support acting as the identity
off its support, and a unit vector spanning the ground space of a gapped
Hamiltonian (`ManyBody.IsGapped` and `ManyBody.groundSpace`). Regional entropies are QICLean's
`ManyBody.regionEntropy`. The chain proof uses only the site-generic layer
`TNLean/Network/` and QICLean: no module of `TNLean/MPS/AreaLaw/` imports
`TNLean.PEPS`, directly or transitively. The two finite-dimensional cores (the
marginal tail bound `Entropy.surprisalTail_cut_le` and the buffered discount
`Entropy.two_mul_condEntropy_le`) are QICLean lemmas stated on an arbitrary
finite set of sites, instantiated here on the chain. The registers of the
physical protocol are the sheets of QICLean's `QICLean/Circuit/Party/Sheet/`, an owner for each
site of the chain, with no encoded holes.

## Statements


| Note statement | Formal statement | Status |
|---|---|---|
| Setting: the chain of `L` sites, intervals, supports, Hamiltonians (`eq:ham`, `eq:gap`) | `ManyBody.interval`, `ManyBody.IsChainSupport`, `ManyBody.ChainInteraction`, `ManyBody.IsGapped`, `ManyBody.groundSpace` | Definitions. |
| Lemma 3.1 (marginal tail bound) at a cut | `ManyBody.ChainInteraction.surprisalTail_regionState_le` with the budget `ManyBody.cutLogBudget` of the chain supports | Proved, from the QICLean core. |
| Rényi entropies near one (`rem:renyi`) | `ManyBody.ChainInteraction.near_one_renyi_entropy_interval_bounds` | Proved on the full closed order interval `[1-u₀, 1]`, with the linear coefficient `512e` and uniform bound `16e √((1 + J/Δ) B_R)`. The statement includes order one, zero eigenvalues and the spectral power formula. |
| `eq:count`, `eq:BR`: split interactions and cut budget of an interval | `ManyBody.card_crossingTerms_interval_le` (`N_R = 2·2^{2R}`), `ManyBody.cutLogBudget_interval_le` (`B_R = 1 + N_R log²(e q^{R+1})`) | Proved; the constants are those of the note. |
| Remark on sharper constants (`rem:sharper`, lines 706–709): full consecutive windows | `ManyBody.ChainInteraction.card_crossingTerms_interval_le_of_consecutive_terms`, `ManyBody.ChainInteraction.log_surprisalMoment_interval_le_of_consecutive_terms` | Proved when every nonzero term has a full `(R+1)`-site window as its designated support. Active crossing count `2R`; physical moment budget `1 + 2R log²(e q^(R+1))` for the original gapped vector. The original all-support Hamiltonian is retained; the restriction concerns every nonzero designated support and excludes shorter boundary windows unless their terms vanish. |
| Single-splitting lemma (Part I, Section 4) | `ManyBody.single_splitting_shells`, with `ManyBody.not_splits_two_shells` as a corollary | Proved, including the initial index zero, later containment, earlier disjointness, and uniqueness. The coordinate-interval statement also permits arbitrary endpoints and range zero. |
| Lemma 4.2 (buffered discount) | `MPS.AreaLaw.two_mul_condEntropy_interval_le`, with `MPS.AreaLaw.chainShellCount` (`m`) and `MPS.AreaLaw.chainDiscountConst` | Proved. Shells of width `R` as in the note; the shell count uses the smaller of the note's energy threshold and the logarithmic one of Remark 6.3 (`Entropy.two_mul_condEntropy_le_logarithmic` in QICLean); energy threshold `Δ/2` in place of the note's `Δ/4`, overlap losses `m log 2` in place of the note's `2 C_E/Δ`, and the shell count omits the note's fourth entry `4096 e (1 + ϑ) B_R`, the term `4096 e ϑ B_R / m` staying explicit in the discount: `docs/paper-gaps/tnlean_one_dimensional_discount_constants.tex`. |
| Lemma 4.2 for a finite family of supports | `MPS.AreaLaw.two_mul_condEntropy_interval_le_of_family_budget` | Proved for any finite family of supports of range `R` such that every interval is split by at most `N` supports with cut budget at most `B ≥ 1`, with the same three-entry shell count (`N_R`, `B_R` replaced by `N`, `B`) and discount `4096 e ϑ B/m + m log 2`. The chain lemma is the case of all supports. |
| Lemma 4.2 with the original polynomial constants (`eq:CE`, `eq:discount`) | `MPS.AreaLaw.two_mul_condEntropy_interval_le_polynomial` | Proved for the printed four-entry shell count and `C_E = 8 N_R J q^(2(R+1))`: `2 S(X∪T) - 2 S(T) ≤ S(X) + 1 + 2 C_E/Δ`. The coefficient-two quadratic comparison gives `E = C_E/m ≤ Δ/4`; the fourth threshold absorbs the tail error. The polynomial constants are local expressions. |
| Original interval constant (`eq:final`) | `MPS.AreaLaw.regionEntropy_interval_le_polynomial` | Proved with `C_int = 8 m R log q + 1 + 2 C_E/Δ`, using the same original `C_E` and four-entry `m`, for every clipped coordinate interval. |
| Prescribed accuracy with the original interval constant (extension of the printed `1/L` statement) | `MPS.AreaLaw.exists_isOpenMPS_norm_sub_le_of_error_polynomial` | Proved for `L ≥ 1` and `0 < ε ≤ 1`: a unit MPS has error at most `ε` and bond dimension at most `⌊exp(C_int + 64 s log(2 L c₀/ε))⌋`, with `s = √((1 + J/Δ) B_R)` and `c₀ = √(2 exp(e/2))`, using the original printed `C_int`. |
| Quantitative two-line MPS bound (`thm:Bshort`) with the original constants | `MPS.AreaLaw.exists_isOpenMPS_norm_sub_le_polynomial` | Proved for every `L ≥ 2`: a unit nonzero open MPS has error at most `1/L`, explicit integer bond dimension `⌊exp(C_int + 64 s log(2 L² c₀))⌋`, and the printed upper bound `2 exp(C_int) (32 exp(e/2) L⁴)^(1/u₀)`, where `u₀ = 1/(32 s)`. Normalization and phase adjustment follow with phase zero. |
| Component factorization with the same gap (`lem:reductions`) | `ManyBody.exists_isGapped_factors_of_kronecker_sum`, `ManyBody.exists_isGapped_factors_of_sum_place` | Proved for two Hermitian factors and for every nonempty finite family of them: the ground vector is the product of normalized factor ground vectors, the energies add, and each factor is a gapped ground vector with the original gap `Δ`. The finite-domain Theorem A below does not use it. |
| Araki–Lieb closure, reductions (Section 2) | `ManyBody.regionEntropy_le_union_add`, `ManyBody.regionEntropy_le_mul_card_boundaryEdges_of_intervals` | Proved. |
| Theorem A for intervals | `MPS.AreaLaw.regionEntropy_interval_le` with the explicit `MPS.AreaLaw.chainIntervalEntropyBound` | Proved; no existential constant. |
| Theorem A, constant linear in `1 + J/Δ` | `MPS.AreaLaw.chainIntervalEntropyBound_le`, `MPS.AreaLaw.chainAreaLawConst` | Proved. |
| Theorem A for subsets of the chain | `MPS.AreaLaw.regionEntropy_le_mul_card_boundaryEdges`, `MPS.AreaLaw.chainAreaLaw` | Proved on the chain of `L` sites (connected domains). |
| Fixed-range logarithmic dimension dependence (`rem:sharper`, lines 711–745) | `MPS.AreaLaw.chainAreaLawConst_le_mul_log_cube`, `MPS.AreaLaw.regionEntropy_le_log_cube_mul_card_boundaryEdges` | For `q ≥ 2`, `C₀(q,R) ≤ K_R log³q`, where `K_R log³2` is `C₀(2,R)` with its energy entry `E_R` replaced by the logarithmic entry `64 e N_R log²(e 2^(R+1))`; the physical bound holds for `q ≥ 1`, with zero entropy when `q = 1`. |
| Full contained consecutive windows (`rem:sharper`, lines 706–748) | `ManyBody.ChainInteraction.cutLogBudget_interval_le_of_consecutive_terms`, `MPS.AreaLaw.chainAreaLaw_of_consecutive_terms`, `MPS.AreaLaw.chainAreaLaw_of_consecutive_terms_polynomial_range` | For nonzero terms assigned to full `(R+1)`-site windows contained in the chain, `B_win = 1 + 2R log²(e q^(R+1))`, and `C₀,win` is `C₀(q,R)` with `N_R` replaced by `2R` and `B_R` by `B_win`. One constant `C = C₀,win(q,R)(1+J/Δ)` precedes all lengths, Hamiltonians, normalized gapped ground vectors and regions. An absolute positive constant, chosen before all physical data, gives `S_Ω(A) ≤ C_abs(1+J/Δ) R log³(q^R) card(∂A)`. Range zero and local dimension one give zero entropy, including the empty chain. |
| Zero interaction range | `ManyBody.ChainInteraction.regionEntropy_eq_zero_of_range_zero` | Every region of a gapped range-zero ground vector has zero entropy, without an added sign or positivity assumption on `J` or `q`. |
| Setting on a finite `Λ ⊂ ℤ` (induced path graph, `eq:ham`, `∂_Λ A`) | `ManyBody.sitePos`, `ManyBody.lineDomainGraph`, `ManyBody.IsDomainSupport`, `ManyBody.DomainInteraction`, `MPS.AreaLaw.domainBoundaryEdges` | Definitions; the sites of `Λ` are labelled in increasing order. |
| Theorem A on a finite `Λ ⊂ ℤ`; first reduction (Section 2) | `MPS.AreaLaw.regionEntropy_le_mul_card_domainBoundaryEdges`, `MPS.AreaLaw.domainAreaLaw` | Proved, with the constant `C₀(q, R)(1 + J/Δ)` of the chain. The reduction uses the zero entropy of the prefixes ending at the gaps of `Λ` (`ManyBody.Interaction.entropy_eq_zero_of_forall_subset_or_disjoint`) and flips of the region on them (`ManyBody.regionEntropy_symmDiff_eq_of_eq_zero`) in place of the factorization over components: `docs/paper-gaps/tnlean_one_dimensional_connected_domain_scope.tex` (resolved). |
| Polynomial-range full-window area law on finite domains | `MPS.AreaLaw.domainAreaLaw_of_consecutive_terms_polynomial_range` | Proved on every finite `Λ ⊂ ℤ` when every nonzero designated physical support is a full `(R+1)`-site interval contained in `Λ`. The same absolute `C_abs`, fixed before all physical data, gives `S_Ω(A∩Λ) ≤ C_abs (1+J/Δ) R log³(q^R) card(∂_Λ A)`, including range zero, local dimension one and the empty domain. Sorted labelling preserves the original terms, `J`, sum and global gap; zero-entropy prefix flips preserve entropy and the exact physical boundary cardinality, with no component factor. |
| Part II, `lem:reset` (information reset) | `ManyBody.ChainInteraction.information_reset` | Proved on the contiguous chain, with only the original full-system gap. The constants precede all system, region and information-bound data. |
| Part II, `lem:logsep` (information at logarithmic separation) | `ManyBody.ChainInteraction.mutualInformation_le_of_logarithmic_separation` | Proved on the contiguous chain for a union of at most k₀ intervals and an arbitrary region at distance at least Dₚ log L, including empty or overlapping interval components. |
| Matrix product states, cut matrices | `MPS.AreaLaw.IsOpenMPS`, `ManyBody.cutMatrix (ManyBody.interval L 0 k)` | Definitions; the cut matrix is QICLean's. |
| Cut ranks bound the bond dimension | `MPS.AreaLaw.isOpenMPS_of_cutMatrix_rank_le` | Proved. |
| Growth between two cuts | `MPS.AreaLaw.rank_cutMatrix_add_le`, `rank_cutMatrix_le_add`, `rank_cutMatrix_le_pow_min_mul`, `rank_cutMatrix_le_pow_forty_mul` | Proved for arbitrary vectors: moving `d` sites across a cut costs at most `q^d` in either direction. Endpoint rank bounds `R` on an interval of length at most `80w` give internal ranks at most `q^(40w) R` when `q ≥ 1`. The endpoint bounds remain hypotheses of this auxiliary result. |
| Proposition 7.1 (`prop:VC`, sequential truncation at prescribed bond dimension) | `MPS.AreaLaw.isOpenMPS_sequentialTruncation_leadingEigenprojection`, with the general form `MPS.AreaLaw.prefixBasisProjection`, `MPS.AreaLaw.isOpenMPS_sequentialTruncation_prefixBasisProjection` | Proved. For a unit vector, projecting each internal cut onto the `D` leading eigenvectors of its marginal gives internal bond dimensions at most `D` and error at most `∑_k √ε_k(D)`, with `ε_k(D)` the sum of the discarded eigenvalues, as in the source. The general form holds for every vector and every ordered orthonormal basis at the internal cuts, which covers every choice within a repeated eigenvalue: `docs/paper-gaps/tnlean_one_dimensional_threshold_truncation.tex` (resolved). |
| Sequential truncation at an entropy threshold | `MPS.AreaLaw.exists_sequentialTruncation` | Proved, as a separate statement: eigenvalues at least `exp(-(S_k + w))` are retained, with cut ranks at most `max 1 (exp(S_k + w))` and error `∑_k √tail_k(w)`. The threshold and prescribed-dimension projectors need not coincide; see `docs/paper-gaps/tnlean_one_dimensional_threshold_truncation.tex`. |
| Prefix-cut projection bounds in the proof of Theorem B | `ManyBody.ChainInteraction.spectralProjectionGE_interval_bounds` | Proved for every natural cut index and `w ≥ 0`: the actual reduced state's projection at `exp(-(C_int + w))` has rank at most `exp(C_int + w)` and discarded mass at most `2 exp(e/2) exp(-w/(32 s))`, where `s = √((1 + J/Δ) B_R)`. |
| Approximation at prescribed accuracy, by the argument for Theorem B | `MPS.AreaLaw.exists_isOpenMPS_norm_sub_le_of_error` | Proved for `0 < ε ≤ 1`, with a normalized approximant and bond bound `⌊exp(C_int + 64 s log(2 L c₀ / ε))⌋`, where `s = √((1 + J/Δ) B_R)` and `c₀ = √(2 exp(e/2))`. |
| Prescribed-accuracy MPS approximation for full contained consecutive windows | `MPS.AreaLaw.exists_isOpenMPS_norm_sub_le_of_error_of_consecutive_terms` | Fix `q ≥ 1`, `R`, `J ≥ 0` and `Δ > 0`. The constants `B_win` and `C = C₀,win(q,R)(1+J/Δ)` precede every `L ≥ 1`, Hamiltonian satisfying the full-window condition, normalized gapped ground vector and `0 < ε ≤ 1`. There is a normalized approximant to `Ω` itself with error at most `ε` and bond dimension at most `⌊exp(C + 64 √((1+J/Δ)B_win) log(2 L c₀/ε))⌋`, where `c₀ = √(2 exp(e/2))`. Local dimension one and range zero are admitted. |
| Theorem B | `MPS.AreaLaw.exists_isOpenMPS_norm_sub_le` with `MPS.AreaLaw.chainBondDimension`; polynomial form `MPS.AreaLaw.chainBondDimension_le_mul_rpow` | Proved; the bond dimension is `⌊exp(C_int + w(L))⌋ ≤ e^{C_int} (2 c₀)^{64 s} L^{128 s}` with `s = √((1 + J/Δ) B_R)`. The approximant is normalized and within `1/L` of `Ω` itself (the note allows a phase). |

Theorem B is proved both by sequential truncation and by the physical
chain-sweep protocol. The latter has the following proved components:

| Protocol component | Formal statement | Status |
|---|---|---|
| Actual terminal main and auxiliary labels, owners and physical dimensions | `ChainSweep.mainOwner`, `auxiliaryOwner`, `physicalDimension` | Defined with every stage-and-side copy retained; scalar physical outputs occur at parties without main sites. |
| Block sizes, stage margins and party count | `ChainSweep.terminal_length_bounds`, `stage_right_margin`, `stage_left_margin`, `physicalDimension_le`, `card_party_le` | Proved for positive local dimension and width and `L ≥ 60w`; these are geometric bounds, not a count of constructed gates. |
| Product initialization | `ChainSweep.exists_initialization` | Proved: the actual main and auxiliary copies are prepared privately from a constructed product input, with no nonprivate gate. |
| Private terminal regrouping and its physical marginal | `ChainSweep.toEuclideanLin_op_terminalRegroupingCircuit`, `physicalDensity_terminalRegrouping` | Proved for every terminal vector, without a product or normalization premise, retaining all auxiliary labels and owners. |
| Terminal copy reference and conditional density error | `ChainSweep.terminalStackReadout_framesVec`, `partialTrace_terminalStackReference`, `traceNorm_terminalStackReadout_sub_le` | Proved for the specified terminal sheets and every local dimension: the reference is `Ω ⊗ Ξ` for arbitrary `Ω`, and unit `Ω` gives unit `Ξ` and the pure main marginal. For unit `Ω`, a terminal vector of norm at most one and distance at most `ε` from that reference has density error at most `2ε`; this does not construct a sweep or establish its required vector-error bound. |
| Birth, death and two-sheet exchange with arbitrary error exponent (`lem:birth`, `lem:exchange`) | `QuantumCircuit.Party.Sheet.birth_bounded`, `death_bounded`, `exchange_bounded` (`TNLean/Network/Party/SheetBoundedChanges`) | Proved from the stated mutual-information bound `I(T:E) ≤ L^(-2p)`, retaining the constructed maps, exact ownership changes and resource counts. Birth and death have error at most `L^(-p)`; exchange is private with error at most `4 L^(-p)`. The death environment is evaluated after the death. No information bound is derived from a Hamiltonian in these local lemmas. |
| One-band assignments and exact endpoints | `OneBand.main₈_eq_changeOwner`, `aux₄_eq_raw`, `exchange_regions` | Proved with half-open integer bands and the real open exchange window, including odd widths. The two retained auxiliary strips have their actual owners. |
| Eight one-band changes and the boundary death, under primitive information bounds | `OneBand.circuits_of_primitive_information`, `boundary_change_of_primitive_information` | Proved conditionally on the eight stated mutual-information inequalities for the original vector. Each circuit has the stated source, effect, coefficient and gate bounds; the exchange is private. These results do not derive the information inequalities from a gapped Hamiltonian. |
| Stage ownership and retired auxiliary copies | `ChainSweep.birth_environments`, `left_band_owners`, `rightBandMain_eq_stageFrame`, `rightRetiredAuxiliary_eq_raw`, `leftRetiredAuxiliary_eq_raw` | Proved from the actual stage assignments and margins, retaining the original stage-and-side copy labels. |
| Labelled history and chronological sheet sequence | `ChainSweep.afterRightFrames_eq_sweepFrames`, `stageBoundaryFrames_eighteen`, `operationFrames_stageBoundary`, `operationFrames_step` | Proved for the specified eighteen-step stages, with one direct first-stage left death followed by seven unchanged boundaries. The zero-stage, one-stage and stationary terminal cases are included. This constructs frame lists, without supplying a circuit between them. |
| Prescribed stage incidence | `ChainSweep.participatingStageIndices_card_le_two`, `scheduledParticipationCount_le_thirtySix` | Proved for the specified participant sets: each party occurs in at most two stages and at most 36 prescribed positions. Actual circuit counts are a separate consequence. |
| Eighteen local circuits from primitive information | `ChainSweep.local_stage_circuits_of_primitive_information` | Proved under the nineteen written information premise forms `I(T:E) <= L^(-24)` for the original vector, with their zero-stage and positive-stage guards. Each actual successive-boundary circuit has at most one nonprivate gate and error at most `4 L^(-12)`; the seven first-stage padding circuits are identities. |
| Conditional chronological middle | `ChainSweep.sweepMiddleCircuit_participation_le_forty`, `sweepMiddleCircuit_nonprivateCount_le`, `sweepMiddleCircuit_resource_bounds`, `sweepMiddleCircuit_norm_and_error` | Proved from the same actual local family: lifetime at most 40, at most `18m` nonprivate occurrences, the recorded gate expansion bounds one, and error at most `4(18m)L^(-12)` for a unit original vector. Initialization and terminal readout are separate. |
| Derived gate support and tagged-link congestion | `ChainSweep.sweepMiddleCircuit_participants_subset_stage`, `sweepMiddleCircuit_participants_level_dist_le_two`, `prefixCrossingLinks_card_le_of_originalCircuit`, `compressedMiddle_prefixCrossingLinks_card_le_24960` | Proved: the actual middle gates lie in prescribed stage participant sets and have level distance at most two. For a tagged compression graph whose links share actual original gates and whose incident degree is at most 3120, every prefix has at most 24960 crossing links. The generic original-circuit version has bound `8d`; it does not assert that physical compression hypotheses have been discharged. |
| Cut rank of the distributed identity-bond network | `DependentBondNetwork.rank_flattening_network_one_le`, `DistributedOperatorContraction.rank_flattening_contractedOperator_column_le` | Proved for every party partition and every actual product-basis input column. The rank is bounded by the product of the alphabets of the tagged crossing links, each counted once. Varying and empty alphabets, loops and parallel links are included; placement and crossing counts are separate. |
| Conditional preparation including initialization and terminal readout | `ChainSweep.exists_preparation_of_local_circuits` | Proved from the actual conditional local family: one constructed product input and one full circuit, at most `18m` nonprivate gates, lifetime at most 40, expansion bounds one, norm at most one, vector error `4(18m)L^(-12)` from the retained-copy reference, and physical density error at most twice that error. Stage support and level distance at most two hold for every original nonprivate gate. |
| Three-party stage support | `ChainSweep.card_le_three_of_subset_stageParticipants` | Proved for every finite subset of the prescribed stage participants. Together with the full preparation support, each original nonprivate gate has at most three participants. |
| Separate arity and lifetime in physical compression | `Compression.card_incidentDistributedLinks_le_of_arity_lifetime`, `PartyCircuit.DistributedConstruction.exists_uniform_sampled_network_sub_pure_le_of_arity_lifetime`, `ChainSweep.exists_physical_sampled_network_with_prefixCrossingLinks_le_1600` | Proved: the same sampled network retains its density error, polynomial alphabets and original-gate witnesses, with degree `2*b*(a-1)`. Physical chain data give degree 160 and at most 1280 crossing links at every prefix. No arity or crossing estimate is an additional physical hypothesis. |
| One compressed column for all cuts | `DistributedOperatorContraction.exists_useful_column_of_sub_pure_le`, `ChainSweep.exists_uniform_sampled_block_column` | Proved under the full uniform compression hypotheses and the original-gate distance bound. The polynomial alphabet constants precede all family members; for each member with error less than one, one nonzero actual column works for every prefix. With separate arity `a`, lifetime `b`, and `8*(2*b*(a-1)) <= chi`, its normalized cut ranks are at most `max(1,ceil(C_p L^alpha))^chi`. |
| Original-site coordinates and cut ranks | `ChainSweep.rank_partyPrefix_eq_cutMatrix`, `rank_partyPrefix_last_eq_cutMatrix`, `rank_cutMatrix_le_of_partyPrefix_bounds` | Proved for the literal inverse main-coordinate vector. Under `q >= 1`, `w >= 1`, `60w <= L` and internal party-prefix ranks at most `R >= 1`, every original-site cut has rank at most `q^(40w) R`. Endpoint and scalar physical factors are retained; no vector normalization premise is needed. |
| Eight original-state information estimates for a band | `OneBand.primitive_separation`, `primitive_information_of_logarithmic_separation` | Proved from physical logarithmic separation, with constants chosen before every chain, state, width and owner assignment. No mutual-information estimate is an input. |
| Birth and first-death information | `ChainSweep.birth_death_separation`, `birth_death_information_of_logarithmic_separation` | Proved for the actual birth environments and the first after-death environment, for the same original ground vector. |
| Local stage circuits from the gapped Hamiltonian | `ChainSweep.local_stage_circuits_of_logarithmic_separation` | Proved from information exponent 24, with no supplied circuit or information bound. Every actual eighteen-step stage retains the seven first-stage identity circuits. |
| Complete physical preparation | `ChainSweep.exists_preparation_of_gappedGroundState` | Proved with constants before all physical instances: one product input and full circuit, lifetime at most 40, at most `20m <= 2L` nonprivate gates, at most three participants per nonprivate gate and level distance at most two. The vector error is at most `26 L^(-11)` and the standard physical-density error at most `52 L^(-11)`. Physical dimensions are at most `q^(80w) <= K L^s`, with `w = ceil(D log L) >= 1` and `60w <= L`. |
| Uniform physical preparation family | `ChainSweep.preparationConstruction`, `exists_uniform_preparation_family` | Proved for the family of every admissible sufficiently large length, Hamiltonian and ground vector. All compression hypotheses, including arity three and lifetime forty, follow for the same circuit, normalized product input, physical order and standard physical marginal. |
| Polynomial original-site bond dimension | `ChainSweep.polynomial_bond_bound_of_ceil_width`, `isOpenMPS_of_polynomial_partyPrefix_bounds` | Proved for the same inverse-coordinate vector. For every natural `chi`, the prefactor is `q^40*(C_p+1)^chi` and the exponent is `max(1,ceil(40*D*log(q))+chi*alpha)`. Both ceiling corrections are retained; `q = 1`, zero compression prefactor and `chi = 0` are allowed. |
| Theorem B by the physical protocol | `ChainSweep.exists_protocol_isOpenMPS_norm_sub_phase_le` | Proved for `q >= 1` and `Delta > 0`, with `C > 0` and natural `n > 0` chosen before all lengths, Hamiltonians and ground vectors. Every `L >= 2` admits a unit, nonzero open-boundary MPS of bond dimension at most `C L^n` and phase error at most `1/L`. One normalized actual column gives all cuts; shorter lengths use exact representations with the same constants. |

The half-open
lattice bands and the distinction between main physical outputs and retained
auxiliary registers are recorded in
[`tnlean_one_dimensional_band_sweep_corrections.tex`](../paper-gaps/tnlean_one_dimensional_band_sweep_corrections.tex).
The one-band declarations belong to `TNLean.MPS.AreaLaw.OneBand`; the
remaining protocol declarations belong to `TNLean.MPS.AreaLaw.ChainSweep`.
The physical information estimates discharge the local information hypotheses,
and the full prepared family discharges the compression hypotheses. Compression
chooses one actual nonzero column before all cuts; its normalization and the
inverse main-coordinate vector give the same final MPS. The auxiliary reference
is a product by original copy, with no product requirement across final parties.
The physical proof uses arity three and lifetime forty of its constructed circuit.
For the same sampled network, the incident degree is at most 160 and every prefix
has at most 1280 crossing links, hence satisfies the printed bound 1600.
One column from that network gives all prefix ranks with exponent 1600. The broader finite-domain forms of the Part II analytic
estimates remain separate from this contiguous-chain proof.

## Analytic estimates for the physical protocol

For the commutator estimate in Part II, Lemma `lem:LR`,
`ManyBody.norm_heisenberg_commutator_le_graphDistance_finset` proves
graph propagation from an arbitrary finite support S, with prefactor |S| and
constants independent of its diameter, the number of sites and the local
dimension. Its restricted-norm version is
`ManyBody.heisenbergCommutatorNorm_le_graphDistance_finset`.
For support diameter R, support cardinality bound v_R and per-site norm budget
b₀, the explicit constants are C = 2 + 4|b₀| exp(2μR) and
v = 2v_R|b₀| exp(2μR) + 1, for μ ≥ 0.

For localization, under polynomial sphere growth K_g(d + 1)^k,
`ManyBody.norm_heisenberg_sub_regionExpectation_graphNeighborhood_le`
bounds the error of the normalized partial trace onto the union of the radius-ℓ
balls about S by C |S|² ‖A‖ K_g T_k exp(v|t| − ℓ/2), for natural ℓ. Here
C and v are the preceding constants at μ = 1, and
T_k = 2^k k! exp(1/2) / (1 − exp(−1/2)). The pure graph tail estimate is
`ManyBody.sum_exp_neg_edist_compl_graphBall_le`.
Neither result requires a diameter bound or nonemptiness assumption on S.

For the undoubled Hamiltonian on the contiguous chain,
`ManyBody.ChainInteraction.sum_norm_terms_containing_le` proves the per-site
budget ∑_{X∋x} ‖h_X‖ ≤ 2^(2R+1) J, with the original real bound J.
No sign assumption is added: an actual site supplies the admissible singleton
{x}, whose norm bound implies J ≥ 0; the assertion is vacuous on an empty
chain.

The finite-path graph satisfies `SimpleGraph.pathGraph_edist`: its extended
distance is the absolute coordinate difference. The lemma
`SimpleGraph.pathGraph_card_sphere_le_two` bounds every distance sphere by
two sites, giving growth coefficient 2 and exponent 0 independently of the
chain length. These statements include the empty chain and all natural
radii. They concern the contiguous path; coordinate distance does not replace
graph distance across holes in a disconnected domain.

The matrix-entry condition for support is the carrier of the
supported-operator algebra `ManyBody.supportedOperators` of QICLean. The paired two-copy construction
`ManyBody.Interaction.doubledFin`, the relabelling of the QICLean doubled
interaction `ManyBody.Interaction.doubled` along the pairing of the two local
values, keeps the same physical supports and has local dimension q² and term
bound 2J. The equality `ManyBody.Interaction.hamiltonian_doubledFin` identifies
its sum exactly with H⊗1+1⊗H in paired coordinates.

On a contiguous chain, `ManyBody.norm_heisenberg_commutator_le_graphDistance_inf`
and `ManyBody.norm_heisenberg_sub_regionExpectation_pathGraph_le`, applied to
the path graph, give both estimates with common decay exponent μ = 1/2 and velocity
v = 2(R + 1)|b₀| exp(2R) + 1. The commutator coefficient is
C = 2 + 4|b₀| exp(2R); the localization coefficient is
C′ = 2C exp(1)/(1 − exp(−1/2)). Localization uses the path-graph neighborhood
`ManyBody.graphNeighborhood (SimpleGraph.pathGraph L) S ⌊ℓ⌋₊` at every real radius
ℓ; for ℓ ≥ 0 it is the exact closed neighborhood of radius ℓ, and for ℓ < 0 it is S.
Empty supports are allowed; their distance to a
site is infinity, with decay factor zero. Only localization requires q ≥ 1.
These are the chain estimates used in Part II. After the reduction to
connected domains, the note explicitly sets `Λ = {1, …, N}`
(`part1_arealaw.tex`, lines 91–93); Theorem B itself is stated on a chain.
These chain estimates supply the physical protocol above.
The graph estimate `ManyBody.norm_heisenberg_commutator_le_graphDistance_inf`
for `ManyBody.lineDomainGraph Λ` gives the same commutator estimate on every
finite integer domain, using its induced-graph
distance and treating infinite distance by exact commutation. It imposes no
diameter bound on the initial support and no connectivity or spectral-gap
hypothesis.

The components of an induced integer graph are order-connected, and each
component of a finite domain is a path on its own number of vertices
(`SimpleGraph.hasse_int_induce_reachable_iff`,
`SimpleGraph.ConnectedComponent.ordConnected_image_hasse_int_induce`, and
`SimpleGraph.ConnectedComponent.nonempty_pathGraph_iso_hasse_int_induce_finset`).
The increasing-coordinate graph isomorphism
`ManyBody.lineDomainGraphIsoHasse`, together with extended-distance
preservation under isomorphism and component inclusion, gives
`ManyBody.lineDomainGraph_card_sphere_le_two`. Thus every finite-distance
sphere has at most two sites; no distance is measured across a missing integer.

With q ≥ 1, the graph estimate
`ManyBody.norm_heisenberg_sub_regionExpectation_graphNeighborhood_le_of_sphere_le_two`
for `ManyBody.lineDomainGraph Λ`, whose spheres have at most two sites, gives
localization on every finite integer domain with the same C′ and v as the
contiguous chain. At a real radius ℓ ≥ 0 its neighborhood is exactly
`S.biUnion (fun x ↦ ManyBody.graphBall (domainGraph Λ) x ⌊ℓ⌋₊)`.
The bound retains |S|², allows empty S, and requires neither a ground state
nor a spectral gap. This completes the two propagation/localization
estimates on finite domains. The additional theorems
`ManyBody.DomainInteraction.information_reset` and
`ManyBody.DomainInteraction.mutualInformation_le_of_logarithmic_separation`
establish reset and logarithmic physical separation on the original finite
domain, using only its original global gap. Their constants precede the domain
and instance data. The chain preparation protocol uses only the chain versions.

For an arbitrary region D of the contiguous chain,
`ManyBody.IsChainSupport.exists_boundary_window_of_split` places every
split support in a window [p+1−R,p+1+R) about an actual boundary edge {p,p+1}.
`ManyBody.card_crossingTerms_le_mul_card_boundaryEdges` therefore bounds
the number of such supports by 2^(2R)|∂D|, including zero range and empty
boundaries. The theorem
`ManyBody.ChainInteraction.partialSwap_difference_eq_sum_crossing`
expresses the actual perturbation FĤF† − Ĥ as a sum of the two replica
terms over these crossing supports, with at most N_R|∂D| labelled terms.
Each difference is Hermitian, remains supported on its original support,
and has norm at most 2J by
`ManyBody.ChainInteraction.partialSwap_term_difference_spec`.
The theorem `ManyBody.ChainInteraction.partialSwap_boundary_spec` places
the perturbation on the actual union of crossing supports, within distance
R of the boundary positions, and bounds its norm by 2J N_R|∂D|.
These assertions retain the original real J and include the empty chain,
zero local dimension and zero range.

The swapped model conjugates the doubled interaction `ManyBody.Interaction.doubled`
by the exchange `ManyBody.pairSwapOp D` (`ManyBody.Interaction.conj`) and relabels
it to local dimension q². It retains the same supports and range and has term
bound 2J (`ManyBody.Interaction.norm_conj_term`,
`ManyBody.Interaction.norm_doubled_term_le`); its operator identity is
`TNLean.Lattice.hamiltonian_relabel_conj_pairSwapOp_doubled`.
The theorem
`ManyBody.ChainInteraction.isGapped_doubledFin_and_conj_pairSwapOp_of_isGapped`
constructs the two ground-state predicates for the actual paired tensor
square Ψ and its swap image Φ. Both vectors are normalized, have energy
2E₀ and inherit the lower gap Δ from the original ground-state predicate
and Δ > 0. No additional positivity or nonemptiness assumption is imposed.

The theorem
`ManyBody.ChainInteraction.norm_relativeGenerator_sub_regionExpectation_le`
localizes the actual relative-evolution generator
G(t) = exp(itK′)(K′−K)exp(−itK′) onto the exact radius-ℓ neighborhood of Z.
Its error is bounded by 4|J| a (R+1)² N_R L exp(v|t|−ℓ/2), where a and v
are the explicit chain locality coefficients at per-site budget
b₀ = 2^(2R+1)(2J). The proof retains the sharper boundary-cardinality
estimate before bounding it by L. It applies to every real time and radius
ℓ ≥ 0, with q ≥ 1 for the normalized expectation, and needs no spectral
hypothesis. The individual crossing terms are localized before summation.

The existing generic theorem
`TNLean.Lattice.exists_regional_physicalBuffer_filter` supplies the
two-sided Gaussian-filter estimates on any finite site set. The theorem
`MPS.AreaLaw.exists_supported_gaussian_integral` constructs a single projected
unitary evolution near Z, before the observable and Gaussian data, and then
the actual supported integral. Its norm is at most the observable norm, and
its error is bounded by C ‖W‖ L²(1+T) exp(vT−ℓ/2), with C,v chosen before
q and all system data and depending only on R,J. This operator is supported on
the path-graph neighborhood of Q∪Z of radius ⌊ℓ⌋, the exact radius-ℓ
neighborhood for ℓ ≥ 0. Empty chains, zero variance and zero cutoff are
included. For the support separation, the margins place the closed balls of
radius ℓ+R about the cores inside D and C
(`ManyBody.graphBall_subset_of_finite_distance_margin` for the path graph), and
`ManyBody.reset_graphNeighborhood_disjoint_cores` then makes the radius-ℓ
neighborhood of Q∪Z disjoint from the cores whenever ℓ+R≤w, for every natural ℓ.
This geometric step allows empty cores and needs no quantum-state assumption.

The theorem `ManyBody.ChainInteraction.information_reset` completes the
contiguous-chain information-reset argument. For every p > 0, it chooses
Cₚ > 0 and a natural L₀ ≥ 1 before the length, Hamiltonian, ground vector,
regions and mutual-information bound b. If D,C are disjoint, R₀ ⊆ D,
C₀ ⊆ C, I(D:C) ≤ b, and both cores have distance greater than
w = Cₚ(1+b+log L) from the corresponding complements, then
I(R₀:C₀) ≤ L^(−p) for L ≥ L₀. The proof derives b ≥ 0 and constructs the
Gaussian filter, its supported approximation, a unitary on the same support
and the product marginal after the actual regional replica swap. Only the
original full-system ground-state gap is assumed. The additive constant in
log(e q^|R₀|) is retained, including q = 1. This is the chain setting of
Part II. The additional theorem
`ManyBody.DomainInteraction.information_reset` proves reset on arbitrary
finite induced-path domains, with intrinsic extended-distance margins and no
additional physical hypothesis; see the connected-domain scope note.

The theorem
`ManyBody.ChainInteraction.mutualInformation_le_of_logarithmic_separation`
proves the contiguous-chain form of `lem:logsep`. For fixed p > 0 and
k₀ ≥ 1, it chooses Dₚ > 0 and a natural L₀ before all system data.
If T is a union of at most k₀ intervals and E is at pairwise coordinate
distance at least Dₚ log L from T, then I(T:E) ≤ L^(−p) for L ≥ L₀.
No disjointness, nonempty-region or sign hypothesis on J is added.
The exact neighborhood of each nonempty clipped interval expands its
endpoints by floor(ρ); empty intervals retain empty neighborhoods.
`MPS.AreaLaw.regionEntropy_graphNeighborhood_pathGraph_biUnion_intervals_le` bounds
the entropy of the actual enlarged union by the number of intervals times
the uniform interval bound, including overlaps. With c̄ = max(0,C_int),
b = 4k₀c̄ and w = Cₚ(1+b+log L), the proof uses the actual regions
D = N_(w+1)(T) and C = complement N_(2w+2)(T). Their mutual information
is at most 2S(D) ≤ b, and Dₚ = 3Cₚ(2+b)+3 gives both strict reset
margins once log L ≥ 1. `ManyBody.ChainInteraction.norm_bound_nonneg`
supplies the sign of J from an actual singleton interaction.
These Part II estimates concern the chain used in Theorem B. The additional
theorem `ManyBody.DomainInteraction.mutualInformation_le_of_logarithmic_separation`
proves the same decay for finite integer domains, with separation in their
original integer positions. Its natural-neighborhood geometry and domain
information-reset theorem retain the original global gap. The arbitrary-domain
entropy theorem above is also proved.

## Constants

The area-law and sequential-truncation constants below are definitions of
`(q, R, J, Δ)` and, for the bond dimension, `L`. The separate compression
statements use existential polynomial constants. In the order the proof fixes
them:

| Name | Value |
|---|---|
| `ManyBody.chainCrossConst R` | `N_R = 2 · 2^{2R}` |
| `cutBudgetConst N q R` | `1 + N log²(e q^{R+1})`, the cut budget for at most `N` split supports |
| `ManyBody.chainBudgetConst q R` | `B_R = 1 + N_R log²(e q^{R+1})`, that is `cutBudgetConst N_R q R` (`cutBudgetConst_chainCrossConst`) |
| `chainEnergyThreshold q R J Δ` | `E_R J/Δ` with `E_R = min {32 N_R q^{2(R+1)}, 64 e N_R log²(e q^{R+1})}` |
| `chainShellCount q R J Δ` | `m = ⌈max {4, E_R J/Δ, 128 √((1 + J/Δ) B_R)}⌉` |
| `chainDiscountConst q R J Δ` | `4096 e (J/Δ) B_R / m + m log 2` |
| `chainIntervalEntropyBound q R J Δ` | `C_int = 8 m R log q + chainDiscountConst` |
| `cutShellConst N q R`, `cutAreaLawConst N q R` | `C₁` and `C₀` below with `N_R` replaced by `N`; the full-window constants are their values at `N = 2R` |
| `chainShellConst q R` | `C₁ = 5 + E_R + 128 B_R`, with `m ≤ C₁ (1 + J/Δ)`; that is `cutShellConst N_R q R` |
| `chainAreaLawConst q R` | `C₀ = (8 R log q + log 2)(5 + E_R + 128 B_R) + 1024 e B_R`, with `C_int ≤ C₀ (1 + J/Δ)`; that is `cutAreaLawConst N_R q R` |
| `chainTruncationWidth q R J Δ L` | `w = 64 √((1 + J/Δ) B_R) log(2 L² √(2 e^{e/2}))` |
| `chainBondDimension q R J Δ L` | `⌊exp(C_int + w)⌋` |

The four original-polynomial statements write their printed `C_E`, four-entry
`m` and `C_int` as local expressions; the table gives the constants of the chain
statements.

The energy constant `E_R` takes the smaller of two estimates of the energy of
the filtered vector: the squared-dimension bound, which gives the polynomial
factor `q^{2(R+1)}`, and the three-lines bound of Remark 6.3 of the note,
which replaces it by `2 e log²(e q^{R+1})`. The second is smaller once
`q^{R+1}` is moderately large, and makes `m` and `C₀` of order
`(1 + J/Δ) B_R` and `R log q (1 + J/Δ) B_R`.

For the full-window specialization, replace `N_R` by `2R` and `B_R` by
`B_win = 1 + 2R log²(e q^(R+1))` in `C₁` and `C₀`; denote the resulting
coefficient by `C₀,win`. The polynomial-range theorem fixes
`C_abs = (1197 + 576 e + 1024 e/log 2) ((log 2)^(-2) + 2((log 2)^(-1)+2)^2)`
before the local dimension, range, term bound, gap, chain length, Hamiltonian,
ground vector and region. Its conclusion includes `R = 0` and `q = 1` through
their zero-entropy statements. The full-window premise is not imposed on the
other area-law results or on the original all-support Hamiltonian.

For the physical protocol, let `D >= 1` and `L0 >= 2` be the uniform width
constant and length cutoff, and let `Cp >= 0` and natural `alpha > 0` be the
uniform compression constants. The proof takes
`n = max(1,ceil(40 D log q) + 1600 alpha)` and
`C = max(q^40 (Cp + 1)^1600,q^L0)`.
The second term covers the finite lengths below the cutoff. The first term
retains the additive ones in both integer ceilings. These choices precede
the length, Hamiltonian and ground vector.
