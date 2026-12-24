# CPSV16 every-label audit

**Date:** 2026-08-10
**Source:** `Papers/1606.00608/MPDO-22-12-17-2.tex`
**Maintained crosswalk:** `docs/audits/2026-05-08-mps-ft-paper-coverage.md`

## Inventory and reproduction

The source contains **187 lexical `\label{...}` occurrences and 183 lexical
label names**.  Removing the commented-out graphical label `biCF` at source
line 336 leaves **186 active occurrences and 182 active names**.  The canonical
disposition ledger is `docs/audits/data/cpsv16-label-dispositions.tsv`.  It
contains one row for every lexical label, with these fields:

- the label name;
- its number of occurrences and exact source lines;
- whether the label is active or inactive in the source;
- one of the six required classifications: `section`, `definition`,
  `equation`, `figure`, `example`, or `theorem-like`;
- an explicit cross-reference disposition.

A validator, run in CI until 2026-11-23, parsed the source independently,
stripped unescaped TeX comments to derive the active occurrence inventory,
checked each occurrence against the ledger activity, verified the exact duplicate
map, compared every label's classification with the maintained snapshot
`docs/audits/data/cpsv16-label-classifications.tsv`, and checked every
theorem- or proof-contained equation and figure occurrence against
`docs/audits/data/cpsv16-contained-result-anchors.tsv`.  It also required the
ledger to contain exactly the 183 lexical labels with one activity,
classification, and nonempty disposition each.  The only inactive name is
`biCF`.

The classification totals are:

| Classification | Lexical names | Active names |
|---|---:|---:|
| Section | 10 | 10 |
| Definition | 10 | 10 |
| Equation | 81 | 81 |
| Figure | 45 | 44 |
| Example | 3 | 3 |
| Theorem-like | 34 | 34 |
| **Total** | **183** | **182** |

The source has four repeated names, each occurring twice:

| Label | Source lines | Disposition |
|---|---:|---|
| `thm1` | 350, 1168 | Theorem 2.10 and its Appendix A restatement |
| `II_cor2` | 355, 1173 | Corollary 2.11 and its Appendix A restatement |
| `eq:II_auxcor` | 358, 1176 | The global conjugacy equation and its Appendix A restatement both carry Corollary 2.11's nonzero-coefficient local correction |
| `eq1:proof.IV.12` | 1838, 1882 | Accidental duplicate: the first occurrence inherits Lemma C.16's complete insertion status, while the second inherits Proposition 4.13's complete rectangular-coisometry status |

Definitions, equations, and figures outside theorem statements and proofs may
be classified as notation or standalone internal material when that is their
actual role.  Every equation or figure label inside a theorem statement or
proof instead explicitly inherits the enclosing result's status and semantic
boundary.  The validator required exactly 58 unique labels and 60 occurrences
of this kind.  Each occurrence is matched by an explicit regular expression
to its exact enclosing-result anchor, including theorem-number boundaries,
statement-versus-proof distinctions, and separate line-specific anchors for
the two duplicated contained labels.  Thus, for example, the six displayed
clauses of Theorem~4.9 inherit
its partial all-sector Case-II status,
and the algebra and fusion clauses of Theorem~4.14 retain their different
coverage boundaries.  This prevents an internal display from being treated as
independently covered when its enclosing literal source result remains partial,
not-ready, or corrected.

## Numbering and appendix structure

The theorem counter includes definitions and examples.  The proportional and
equal fundamental-theorem statements are therefore **Theorem 2.10** and
**Corollary 2.11**, not Theorem II.1 and Corollary II.2.  The source appendices
are:

- Appendix A: proofs of Section 2;
- Appendix B: proofs of Section 3;
- Appendix C: proofs of Section 4, including Proposition 4.13 and Theorem 4.14;
- Appendix D: additional results.

In particular, the proofs of Proposition 4.13 and Theorem 4.14 are subsections
of Appendix C, and the decorrelation results are in Appendix D.

## Boundary-theory labels

The Section 4.2 boundary interlude has a dedicated Chapter 21 section. The
smallest faithful local slice is complete, while the fixed-point implication
remains a missing statement:

| Source label | Source line | Disposition |
|---|---:|---|
| `Section:Boundary` | 694 | Partially represented by the Chapter 21 PEPS-boundary section; the local contraction is complete and the bulk-to-boundary implication is a missing statement |
| `PEPS-single tensor` | 697 | The homogeneous rank-five component function is the input to `TNLean.PEPS.localBoundaryMPOTensor` and Blueprint `def:peps_local_boundary_tensor`; no separate public local-tensor wrapper is introduced, and distinct horizontal and vertical dimensions are a project generalization |
| `PEPS-square-lattice` | 701 | Homogeneous repetition is represented by using one component function at every site; the full finite two-dimensional contraction is outside this local slice |
| `PEPS-transfer-operator` | 710 | Blueprint `def:peps_transfer_fixed_point` is an unlinked statement marked `\notready`; the completed local boundary tensor is not identified with a selected transfer fixed point |
| `PEPS-RFP` | 717 | Blueprint `def:peps_rfp_relation`, the coarse-graining and refinement channel nodes, and `thm:peps_rfp_implies_boundary_rfp` are missing statements marked `\notready` with no `\lean{}` tags; the physical isometry spaces, external virtual identifications, fixed-point choice, and refinement factor are absent from the source diagrams |

The local ket-bra boundary tensor in the unlabelled display at source lines
721--724 is formalized by `TNLean.PEPS.localBoundaryMPOTensor` and its
packed-coordinate formula. Both the PEPS physical leg and the inward virtual
leg are contracted between ket and bra. The remaining ket and bra vertical
legs are the MPO physical coordinates, and the bonds group the corresponding
left and right ket-bra pairs. The tensor therefore has physical dimension
$D_{\mathrm v}$ and bond dimension $D_{\mathrm h}^2$. Leg ordering and
product-index packing are project coordinate conventions. Taking the
contracted pair $(s,b)$ as an ancillary coordinate gives an explicit local
purification with bond dimension $D_{\mathrm h}$. Consequently,
`TNLean.PEPS.localBoundaryMPOTensor_isLPDO` and
`TNLean.PEPS.localBoundaryMPOTensor_isMPDO` prove local purification and
positive semidefiniteness on every nonempty chain without fixed-point or
channel assumptions.

The earlier one-contraction formula, named
`TNLean.PEPS.doubledLocalTransferMPOTensor`, left both vertical legs open and
assigned physical dimension $D_{\mathrm v}^2$. It was definition drift from
FigureDavid1 and has been removed without an alias. The local boundary-tensor
declaration is now a faithful, proved statement. By contrast, the
FigureDavid0-to-FigureDavid2 implication is
not a proof hole behind a well-specified theorem: the source does not supply
enough algebraic data to state the construction and prove that the displayed
maps are trace-preserving and completely positive on the full boundary
algebras. Treating those channel properties as hypotheses would produce only a
conditional helper. The missing specification is recorded in
`docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`, and issue #7371
remains open.

## Literal mixed-state ZCL definition

Source Definition 4.2, label `DefinitionZCL` at line 736, is complete in
Blueprint `def:mpo_physical_trace_idempotence` and
`MPOTensor.IsPhysicalTraceIdempotent`, with
`MPOTensor.isPhysicalTraceIdempotent_iff` recording the equation
$\mathcal T_M^2=\mathcal T_M$. The source label is mapped only to this literal
predicate. `MPOTensor.IsSourceZCL` remains a separate nonzero up-to-scalar
relation and is not the fixed-tensor definition.

The length-independence sentence at lines 740--742 is recorded separately.
The insertion `MPOTensor.verticalLoopWith` has the source orientation
$\mathbb E_O=\sum_{i,j}O_{ji}M^{ij}$, and
`MPOTensor.periodicTwoPointCorrelation` is the unnormalized periodic
contraction obtained from equation `Corr` at lines 490--496 by replacing the
pure transfer matrix with the physical-trace transfer. At fixed arbitrary
middle gap, literal idempotence makes this contraction ring-length independent
between any two positive wrapping gaps; the unchanged middle gap may be zero,
so adjacent marked sites are included. This is a scope-restricted completion
at the positive-varied-gap boundary. Separately, equal gap sums give fixed-ring
distance independence for observables nonadjacent on both complementary arcs
when all four compared gaps are positive. The unrestricted claim comparing a
zero varied gap with a positive one is not made. This zero-power boundary and
the fact that normalization is introduced only later, at lines 792--793, are
recorded in
`docs/paper-gaps/cpsv16_mpdo_zcl_correlation_length_boundary.tex`.

## Examples

Three examples carry labels and therefore occur in the TSV ledger.  The fourth
is unlabelled and is recorded here and in the maintained coverage crosswalk.

| Source result | Source line | Role | Disposition |
|---|---:|---|---|
| Example 3.4, `Ex:ZCL` | 453 | CID does not imply a renormalization fixed point | **Complete** in Chapter 15: `def:cpsv16_example_34_tensor`, `thm:cpsv16_example_34_mpv`, `thm:cpsv16_example_34_cid`, and `thm:cpsv16_example_34_not_rfp` |
| Example 4.10, `ExZCLnoSAL` | 898 | ZCL does not imply SAL | **Complete for the corrected fixed-$p=1/4$ witness.** The printed repeated-left channel is corrected to a left-right flip. `CPSVExample410Operator` proves that the corrected tensor is an MPDO with source ZCL, `CPSVExample410Spectrum` proves the full one- through four-site operator spectra, including zero multiplicities $0$, $8$, $48$, and $248$, and `CPSVExample410Entropy` derives the exact tensor block entropies and the positive defect $I_2-I_1=\frac1{16}\log\!\left(\frac{2^{32}7^7}{3^3 5^{20}}\right)$. Hence the tensor satisfies $\mathrm{IsSourceZCL}\land\neg\mathrm{IsSAL}$. The spectra and exact entropy and linking calculations are project-derived consequences of the corrected reading, not formulas printed in CPSV16. No universal claim in $p$ is made, and the printed exception list also misses $p=1$ |
| Example 4.11, `ExSALnoZCL` | 908 | SAL does not imply ZCL | Printed SAL claim refuted for the literal finite periodic family; exact spectra, entropy, and effective/ambient non-SAL are formalized, while `CPSVExample411SourceZCL` proves that both physical-trace transfers are nonzero and fail the literal Definition 4.2 idempotence diagram, as well as its scale-invariant repair; no legacy doubled-index ZCL or thermodynamic claim is made |
| Example 4.12, unlabelled | 932 | The toric-code boundary tensor is claimed to be SAL, ZCL, and RFP, but not of the simple GSNNCH form | The formula, positivity, one-site trace loss, and SAL are complete. The printed tensor satisfies $\mathcal T_M^2=2\mathcal T_M\ne\mathcal T_M$, so literal ZCL and the trace-preserving channel equations are false for that representative. For $\widehat M=(1/2)M$, explicit parity channels prove the bare channel predicate without added hypotheses; its horizontal normal-block weights have modulus $1/\sqrt2$, so the line-246 unit-weight convention is not supplied. Independently, the normalized four-site state has a strict SSA defect. A four-site Definition 4.8 decomposition gives positive commuting overlapping factors and hence a quantum Markov decomposition for $A=\{0\}$, $B=\{1,3\}$, $C=\{2\}$. The exact coordinate identity therefore proves that the printed tensor is not GSNNCH, discharging the tasks tracked in #6072 and #6045 without extra hypotheses. This Markov implication is derived from Definition 4.8 rather than printed as a separate CPSV16 lemma. |

## Appendix D omissions and corrections

The every-label pass found four active Appendix D labels that the earlier
theorem-only crosswalk had treated as generic diagrammatic or internal material.
Their dispositions are:

| Source label | Source line | Disposition |
|---|---:|---|
| `RFP-gauge` | 2101 | The printed pure-state equivalence is false.  The cube-phase tensor blocks to itself up to swap gauge-phase but has non-idempotent transfer.  The exact source-shaped counterexample is formalized in `TNLean/MPS/RFP/GaugeBlockingCounterexample.lean` and Blueprint node `thm:cpsv_pure_rfp_gauge_status`; issue #5920 is closed.  The former printed-status stub `thm:cpsv_rfp_gauge_printed_status` was removed in favor of this `\leanok` refutation node. |
| `Strong-RFP` | 2110 | The unnormalized structural predicate is `MPOTensor.IsStrongRFP`, with literal relation $M_2=U(M_1\otimes P)U^\dagger$, $P\geq0$, and physical-closure equivalence recorded in Blueprint nodes `def:mpdo_strong_rfp` and `thm:mpdo_strong_rfp_phys_close`. Its general periodic geometric-rank implication and the Fibonacci obstruction are complete. |
| `rank-Fibonacci` | 2122 | The periodic rank formula, its non-geometricity, and the resulting $\lnot\,\mathrm{IsStrongRFP}$ theorem are complete for every positive choice of fusion weights with the prescribed Fibonacci support; see Blueprint nodes `thm:cpsv_fibonacci_periodic_rank`, `thm:cpsv_fibonacci_operator_rank_not_geometric`, and `thm:cpsv_fibonacci_not_strong_rfp`. |
| `eq:1` | 2158 | This is the internal diagonalization calculation supporting `rank-Fibonacci`, not an independent theorem. |

The mixed-state question following `RFP-gauge` cannot be treated as an extension
of a valid pure-state theorem. For `Strong-RFP`, the unnormalized local
structural predicate, physical-closure equivalence, and periodic geometric-rank
implication are complete. The concrete Fibonacci periodic rank formula and its
non-geometric consequence prove that the canonical Fibonacci diagonal MPO
is not `MPOTensor.IsStrongRFP`.

## Source-statement status nodes

The following Blueprint nodes state the literal printed claims separately from
corrected Lean results.  Nodes that already existed were retained; new nodes
were added only where a corrected `\leanok` theorem had obscured the status of
the printed statement.

| Source result | Literal-source Blueprint node | Corrected or partial formal coverage |
|---|---|---|
| Proposition 2.7 | none since the nonzero-coefficient convention; anchor on `thm:cpsv_bnt_characterization` | `thm:cpsv_bnt_characterization` |
| Theorem 2.10 | none since the nonzero-coefficient convention; anchor on `thm:cpgsv_multiblock_ft_source` | `thm:cpgsv_multiblock_ft_source` |
| Corollary 2.11 | none since the nonzero-coefficient convention; anchor on `thm:cpgsv_equal_case_source` | `thm:cpgsv_equal_case_source` |
| Theorem 3.8 | none; anchor on `thm:zcl_iff_rfp` | corrected equivalence for arbitrary weights and multiplicities, `thm:zcl_iff_rfp`; the printed notion of zero correlation length is characterized in `thm:cid_iff_bond_dimension_one` |
| Theorem 3.10 | none; anchor on `thm:mps_rfp_zcl_nncph` | corrected three-way equivalence for arbitrary weights and multiplicities, `thm:mps_rfp_zcl_nncph` |
| Theorem 3.11 | none; anchor on `lem:cpsv_rfp_repeated_virtual_copies` | corrected equivalences for virtual copies, `lem:cpsv_rfp_repeated_virtual_copies`, and for a physical summand per block, `thm:cpsv_rfp_physical_summand_blocks` |
| Corollary 3.12 | none since the nonzero-coefficient convention; anchor on `thm:cpsv_phase_class_residual_isometries` | phase-class residual-isometry results in Chapter 26 |
| Theorem 4.4 | none; summarized in the remark `rem:cpsv_theorem44` | the adopted one-site presentation gives the proved equivalence of clauses (i) and (ii); clause (i) implies clause (iii), the repeated-copy density formula, whose converse is refuted by `lem:cpsv_prfp_product_state_counterexample`, while the bare global-family equation is tracked as a distinct weaker reading in Chapter 21 |
| Proposition 4.5 | none; summarized in the remark `rem:cpsv_prop45`; `thm:cpsv_prop45_limit_counterexample` | monotonicity and finite-chain bounds remain separate proved results; the unrestricted limit clause is formally refuted by the parity MPDO |
| Theorem 4.9 | `thm:cpsv_theorem49_printed_status`; `thm:mpdo_sal_zcl_bnt_sector_structure`; `thm:mpdo_theorem49_iv_to_v_counterexample` | completed implications; the ambient counterexample is in biCF and refutes the printed representativewise assertion in (ii)$\Rightarrow$(iv), while the exact repeated-copy capstone refutes literal (iv)$\Rightarrow$(v) |
| Theorem 4.14 | none; anchor on `thm:mpdo_cpsv_bnt_rfp_equivalence` | algebra equivalence and corrected active-support fusion equivalence |
| Lemma A.5 | none since the nonzero-coefficient convention; anchor on `thm:bounded_power_sum_multiset` | `thm:bounded_power_sum_multiset` |
| Corollary A.6 | none since the nonzero-coefficient convention; anchor on `cor:sector_bnt_proportional_unitary_sector_match` | unitary refinements in Chapter 11 |
| Proposition C.14 | none since the printed-status stub `thm:cpsv_prop_c14_printed_status` was removed as redundant; anchor on `thm:mpdo_canonical_bnt_proportional_sectors_zcl_sal` | `thm:mpdo_canonical_bnt_proportional_sectors_zcl_sal` |
| Examples 4.10--4.12 | `thm:cpsv_examples410_412_status` | Example 4.10 is complete for the corrected fixed-$p=1/4$ witness under #6301; Example 4.11's printed SAL clause is refuted and its printed non-ZCL clause is verified under #6302; Example 4.12 has the literal normalization obstruction, normalized channel equations, strict four-site SSA defect, and full GSNNCH exclusion complete under #6038, with the line-246 unit-weight boundary recorded |
| Appendix D `RFP-gauge` | none since the printed-status stub `thm:cpsv_rfp_gauge_printed_status` was removed; anchor on `thm:cpsv_pure_rfp_gauge_status` | exact cube-phase refutation completed under closed issue #5920 |
| Appendix D Fibonacci periodic rank formula | `thm:cpsv_fibonacci_periodic_rank`; `thm:cpsv_fibonacci_operator_rank_not_geometric`; `thm:cpsv_fibonacci_not_strong_rfp` | complete periodic rank formula, non-geometricity, and $\lnot\,\mathrm{IsStrongRFP}$ conclusion |

Example 3.4 no longer needs a separate source-status node.  Chapter 15 states
and proves the exact printed tensor, its positive-length MPV, physical
correlation independence, and failure of the renormalization fixed-point
equation.  The corresponding declarations are
`MPSTensor.cpsvExample34Tensor`, `MPSTensor.cpsvExample34_mpv`,
`MPSTensor.cpsvExample34_isPhysicalCID`,
`MPSTensor.cpsvExample34_not_isTransferIdempotent`, and
`MPSTensor.cpsvExample34_not_hasPhysicalBlockingIsometry`.

Proposition 4.13 is already represented by a theorem with the literal CPSV
canonical-form hypotheses and the correct rectangular coisometry orientation;
a second source-status node would duplicate it.  The Case-II structure node
`thm:mpdo_sal_zcl_bnt_sector_structure` is now a proved false-source result.
The blocked-channel node `thm:mpdo_sal_zcl_blocking_channels` is distinct from
the conditional representative-channel and outer-sector constructions. It is
now a proved false-source result: the complete ambient
witness has a two-site Hermitian closure of trace norm $337/250$ and
three- and four-site closures of trace norm $27/20$, so trace-norm
contractivity refutes Proposition~C.15 itself.

## Semantic boundaries retained

- A zero-coefficient canonical-form block is invisible to all positive-length
  MPVs.  The formalization reads the source's line-246 normalization as the
  standing convention that every canonical-form coefficient is nonzero, so
  Proposition 2.7, Theorem 2.10, Corollary 2.11, Lemma A.5, and Corollary A.6
  are stated directly under that convention; the separate printed-status
  nodes that recorded the zero-coefficient reading were removed
  (`docs/audits/2026-08-23_nonzero_coefficient_convention.md`).
- Theorem 3.8 and Theorem 3.10 retain the raw-weight and adjacent-region
  counterexamples.  Corrected positive-gap results are not classified as
  literal source coverage.
- Theorem 3.11 lacks the repeated-copy physical routing needed to interpret its
  displayed shared isometry.  Corollary 3.12 is false for an arbitrary BNT but
  complete for active phase-class representatives.
- The adopted one-site presentation gives the proved equivalence of Theorem
  4.4 clauses (i) and (ii). A trace-invisible nilpotent hidden sector shows only
  that the bare positive-length global-family equation is weaker than that
  presentation. Equivalence with clause (iii), the repeated-copy density form,
  remains open.
- Proposition 4.5's monotonicity and finite-chain bounds are proved and retained
  separately.  Its unrestricted thermodynamic-limit clause is formally refuted
  by an MPDO whose mutual information has no real limit at any fixed nonempty
  cut.  Aperiodicity or convergence is a genuine boundary condition absent from
  the printed proposition.
- Lemma C.10 (`lemmus`) is linked to the exact literal-ZCL theorem. The former source node used the broader positive-up-to-scale relation; that valid generalization remains separate.
- Theorem 4.9(iv)$\Rightarrow$(v) is refuted by the scalar BNT presentation
  with raw copy weights $1$ and $1/2$: explicit component witnesses establish
  all standing hypotheses, condition (iv), and MPDO positivity of the blocked
  tensor, but Definition 4.1 for that block would force
  $1+2^{-4}=1+2^{-2}$. This is an unfaithful statement, not an unfinished
  outer-sector assembly. At virtual bond dimension one, SAL and literal ZCL do
  give the complete normalized one-sector factorization; this is a conditional
  boundary specialization, not the all-sector theorem. The four-letter
  rank-one neighboring-trace obstruction is embedded into a five-letter
  ambient tensor with normalized BNT coefficients $(\mu,1)$ and
  $0<|\mu|<1$. Its two normal representatives form a BNT presentation in
  biCF, and the tensor has simple canonical form, MPDO positivity, SAL, and
  literal ZCL. Its first absorbed representative has no normalized rank-one
  neighboring-trace factorization, so the printed source-context assertion in
  (ii)$\Rightarrow$(iv) is false.
  Complementary one-site supports give SAL; virtual-gauge invariance and
  isometric physical descent reduce a hypothetical factorization to the
  four-letter obstruction. Proposition C.7 and the projector-controlled
  outer-sector construction remain valid conditionally for a supplied
  factorization. Independently, a length-independent ambient virtual boundary
  and a trace-preserving physical recovery carry the four-letter trace-norm
  obstruction to the same complete ambient witness. This refutes every
  two-to-three blocking channel asserted by Proposition~C.15 and the
  twice-applied two-to-four refinement map. The direct sector-mixing
  alternative formerly tracked in #6793 is not a separate source statement.
  The
  printed proof of `prop3to4` has separate proof-path drift because it invokes
  the ZCL lemma `lemmus` although its displayed statement assumes only
  condition-(iv) data; the completed Lean proof avoids that hidden hypothesis.
- Theorem 4.14 is complete for the algebra clause and for the corrected
  active-support fusion clause.  This is not the unrestricted printed fusion
  statement.
- Proposition C.14 uses zero correlation length in its proof through
  Proposition C.9 although the printed statement omits it.
