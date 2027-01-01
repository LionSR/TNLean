# Which local fields can a twisted ring identify?

**For compact free bosons, one energy and one phase per order-three
shift determine the local theory.** The energy is the cost of the
lightest state on the twisted ring. The phase comes from shearing its
spacetime torus three times. Keep the addition law of twists and
use the same labels for both measurements.

Here is the whole experiment for $d$ bosons.

1. Find $2d$ independent commuting symmetries of order three. They
   [must be shifts](finite-shift-recognition.md) in some current basis.
2. For each group element keep the lowest energy with that twist
   and the phase from moving its symmetry past the right end of its
   cubed string.
3. Match both columns under a single group isomorphism. Each match
   gives a unique identification of the charges that preserves
   the products of the local fields up to rephasing.

Why measure energy? Even **all finite invertible symmetries**, with
their junctions and boundaries, give the
[same answer](finite-shift-reflections.md) for a circle at squared
radius $2$ and at $3$. Their smallest nonzero costs are $1/2$ and
$1/3$. Including every finite family of noninvertible defects can
separate these two examples. Even that larger collection agrees at
squared radii $6$ and $3/2$ under the usual sewing tests. The
[circle classification](circle-defect-classification.md) gives the
exact ambiguity.

There are two useful meanings of “the same”. We can compare **all**
local fields, or we can ask if **some finite symmetries** on the two
sides leave the same local fields invariant. In both comparisons we
keep the vacuum, the left and right stress tensors and all products
among the fields being compared.

| Question for $d$ compact bosons | Answer |
| --- | --- |
| Which symmetry topological orders come from finite shifts? | The same family for every metric and antisymmetric background. It has no greatest finite member. |
| When do two rational theories have matching invariant fields for some finite shifts? | Exactly when their target metrics are isometric over the rationals. One can read the deciding Witt class from the family by adding one bit to each bulk sector. |
| When do all local fields agree, including their products? | Exactly when their order-three energies and phases match additively. This works at rational and irrational points. |

The additional bit records whether a sector contains a purely
left-moving state. The [chiral test](finite-shift-chiral.md) explains
why an unbounded family of yes-or-no questions can answer the second
question, and why no fixed finite list suffices. A single level
suffices for the third because it measures energies.

This answers a restricted version of
[TNLean #11725](https://github.com/LionSR/TNLean/issues/11725).
Chatterjee, Ji and Wen [§III, (26)–(28)](https://arxiv.org/pdf/2212.14432#page=13)
allow a collection of emergent symmetry topological orders (symTOs).
We use two collections. One takes all finite defect families
transmitting a full set of boson currents, with the current sources,
cycle exchange and vacuum sewing in the [defect argument](finite-shift-defects.md).
The other takes all finite groups of effective invertible internal
lines. They overlap in the finite shifts. In one dimension we
also compare [all finite families](circle-defect-classification.md#the-experiment)
under explicit sewing conditions, without requiring conserved
currents.

## The test by hand

For one circle the two twist labels $m,w$ are the momentum and
winding shifts in units of one third. Set $a=(m,w)$ modulo three. Write
$c(0)=0$, $c(1)=c(2)=1$ and $\omega=\exp(2\pi i/3)$. At squared
radius $R^2$ the two readings are

$$
 f(a)=c(m)/R^2+R^2 c(w),\qquad t(a)=\omega^{mw}.
$$

| Twist at $R^2=2$ | $18$ times the lowest scaling dimension | Phase after three shears |
| --- | ---: | --- |
| $(1,0)$ | $1/2$ | $1$ |
| $(0,1)$ | $2$ | $1$ |
| $(1,1)$ | $5/2$ | $\omega$ |
| $(1,-1)$ | $5/2$ | $\omega^{-1}$ |

The last two costs are equal, so the two basic directions are
orthogonal for the energy. Their mixed spin pairing is $1$ modulo
three. In this example its absolute value is at most
$\sqrt{(1/2)\,2}=1$, so it is exactly $1$.
Exchanging the two directions gives the dual radius.

The squared radii $2,8,3$ illustrate both comparisons. Changing
$2$ to $8$ lowers the least nonzero cost to $1/8$, yet the fields with
**even winding** at $2$ match those with **even momentum** at $8$.
The change $(m,w)\mapsto(2m,w/2)$ preserves energy, spin and charge
addition. Changing $2$ to $3$ loses even this weaker agreement,
since $3/2$ is not a rational square.

## What the open end adds

A one-site calculation explains the phase column. On three clock
states set $U|j\rangle=|j+1\rangle$ and $Z|j\rangle=\omega^j|j\rangle$.
The [lattice construction](finite-shift-lattice.md#read-the-anomaly-with-two-open-intervals)
has two clocks per site, one for the angle and one for its outgoing
link. Cubing a winding string on an open interval leaves $Z^m$ at
its right end and the inverse at its left. Closing the string cancels
them. On the one-site ring the symmetry and the right endpoint obey

$$
 D_{m,w}=U^{-w}\otimes Z^m,\qquad Y_m=Z^m\otimes I,\qquad
 D_{m,w}Y_m=\omega^{mw}Y_mD_{m,w}.
$$

That scalar is exactly the last column of the table. More generally,
$Z^p\otimes U^v$ picks up $\omega^{mv+wp}$, so a physical insertion
can label a transition by both momentum and winding. Measuring only
the closed fusion rule $D_aD_b=D_{a+b}$ misses this endpoint test.

The clocks record the symmetry. For energies, use the local chain
with a continuous rotor and an integer link. The [measurement
table](finite-shift-lattice.md#which-parts-can-you-measure) explains
where energy calibration enters and what traces can miss.

## Statement

Take an ordinary unitary toroidal CFT of $d$ bosons. Include rational
points and points with extra currents. Its integral charge lattice $L$
has rank $2d$. A charge $x$ has a lowest state with twice the scaling
dimension $Q(x)=x^T Hx$ and spin $s(x)=x^T Bx/2$. The energy matrix $H$
is positive, $B$ is even unimodular of signature $(d,d)$, and
$BH^{-1}B=H$. In a momentum and winding basis $s(m,w)=m\cdot w$.

For any one integer $n\ge3$, take the group $A=L/nL$ of shifts of order
dividing $n$. The spatial twist $a$ displaces the charges by a lift of
$a$ divided by $n$. With the vacuum energy subtracted, record

$$
 f(a)=2n^2\Delta_{\min}(a)=\min_{x\bmod nL=a}Q(x),\qquad
 t(a)=e^{2\pi i s(x)/n}\quad (x\bmod nL=a).
$$

The phase is independent of the lift. It is the common phase under
$n$ Dehn twists, since the oscillators have integer spin. It can also be
measured with an open interval.

**Classification.** Each additive matching of these two columns lifts
to a unique integral map preserving $Q$ and $s$. A matching exists if
and only if the oriented local theories agree, meaning a unitary
identification preserving the vacuum, both stress tensors and all
operator products. Uniqueness concerns the charge map. Charged fields
still admit rephasings. The result makes no claim about a microscopic
finite-depth circuit between different lattice regulators.

Equivalently keep the full marked level-$n$ bulk and the energy
column. Its anyon group is $L/n^2L$, its distinguished electric
subgroup is $nL/n^2L$, and its topological spin is
$\exp(2\pi i s(x)/n^2)$. The $n$th power descends to the flux
quotient $A$ as $t$. [Every additive phase matching lifts](finite-shift-defects.md#the-full-marked-bulk-behind-the-phase)
to a marked bulk isometry. Such bulk lifts can have choices.

## Why order three works

Here is the inverse theorem apart from physics. For an additive lattice
$L$ with positive quadratic energy $Q$ and any $n\ge3$, the group
$A=L/nL$ with the function
$f(a)=\min_{[x]=a}Q(x)$ determines the lattice **with** its labels.
Each additive identification preserving $f$ lifts uniquely to an additive
energy isometry.

Choose a shortest vector $x$ outside the subgroup $P$ generated so far,
starting with $P=0$. Continue until the vectors generate $L$. Ties are
arbitrary. One can make the choice by scanning in order of increasing
energy. This terminates since a bounded energy ball is finite and some
ball contains a basis. The subgroup need not be primitive.

Write $[x,z]=Q(x+z)-Q(x)-Q(z)$. Every chosen vector satisfies
$[x,z]\ge-2Q(z)$ for all $z$. Otherwise
$Q(x+z)+Q(-z)<Q(x)$ by expansion. Both summands in
$x=(x+z)+(-z)$ then belong to $P$, a contradiction.
In particular $Q(x+nz)>Q(x)$ for nonzero $z$ and $n\ge3$.

The key point is that a **pair** of chosen vectors saves one unit.
Let $y$ be either sign of an earlier choice.

* If $z\in P$, then $x+z$ lies outside $P$. Hence $[x,z]\ge-Q(z)$.
* If $z\notin P$, then $y+z$ lies outside $P$. Hence
  $Q(y+z)\ge Q(x)\ge Q(y)$, so $[y,z]\ge-Q(z)$.

In either case $[x+y,z]\ge-3Q(z)$. Thus both $x+y$ and $x-y$
minimize in their classes modulo $n$. The argument allows a new generator
to enlarge the subgroup without increasing its rank.

Lift the chosen labels to arbitrary minimizers in a second realization.
Their individual energies agree with those in the first. Each sum and
difference has energy at least its first value. The two inequalities
are equalities since the parallelogram law fixes their sum. Thus the
Gram matrices agree. Every integral relation is detected by zero
squared norm, so the lifts extend to an isometric embedding. Reverse
the comparison. Both composites fix the chosen generators because
their minima are unique in their residue classes. This proves existence
and uniqueness of the required isometry.

## Why a phase gives an integer

The spin pairing gives an integral identification $B:L\to L^*$.
Compatibility $BH^{-1}B=H$ makes it an isometry to the dual energy.
In basis-free terms, $Q(x)$ is the least real $c$ for which
$B(x,y)^2\le c Q(y)$ for every lattice vector $y$. Indeed the optimum
over real $y$ is $x^TBH^{-1}Bx$. Rational directions are dense and the
ratio is unchanged by clearing denominators.

Use the energy isometry to compare two candidate spin pairings $B,B'$
on the same lattice. Polarizing $t$ gives

$$
 \frac{t(a+b)}{t(a)t(b)}=\exp(2\pi i B(a,b)/n).
$$

Thus $B$ and $B'$ agree modulo $n$. The integral energy isometry
$R=B^{-1}B'$ is the identity on the labels. Uniqueness forces $R=1$.

The left and right momentum Gram matrices are $(H+B)/2$ and $(H-B)/2$.
They determine all current contractions and all vertex exponents.
Vertex cocycles with the same commutator differ by a symmetric cocycle,
which can be removed by rephasing since $L$ is free abelian.
Conversely an isomorphism transports the current Cartans to Cartans,
which can be aligned by inner symmetries even at enhanced points.
The [operator argument](finite-shift-defects.md#local-operators) gives
the details.

## The exact ambiguity at order two

Suppose the energy lattice has been identified. If we know only spin
parity, $R$ above is the identity modulo two. Its square is the identity
modulo four, so the same uniqueness theorem gives $R^2=1$.
Both projectors $(1\pm R)/2$ are **integral**. Their images split $L$
orthogonally for $H$ and for $B$, since $R$ is an energy isometry and
$BR=B'$ is symmetric. On these two factors $B'$ equals $B$ and $-B$,
respectively. Both spin pairings have balanced signature, so the flipped
factor is itself balanced. Each restriction is even unimodular, with
compatible energy. This is precisely an exchange of left and right on
a decoupled torus factor. Every such exchange preserves spin parity.

In particular, a theory with no such proper factor is fixed up to an
overall reversal. In general one can lose more. The
[explicit counterexample](finite-shift-defects.md#why-the-same-labels-are-essential)
has the same ordinary torus partition function, the same energies of
every shift twist and the same spin parity, yet different current
brackets even after an overall reversal. This establishes the failure
of the two-column order-two test without assuming that the energy
lattice can be recovered from order-two minima alone.

## Using the result

* [Defects, boundaries and operator products](finite-shift-defects.md)
  gives the precise hypotheses, the counterexample, and comparisons
  with critical Ising, Potts and Fibonacci systems.
* [A lattice experiment](finite-shift-lattice.md) constructs the
  Hamiltonian and finite MPO, proves the open rank bound, and explains
  how transfer moments and localized endpoints supply the two readings.
* [Reconstruction and error bounds](finite-shift-bounds.md) gives a
  table-only procedure, a moderate-order test and a quantitative
  bound for imperfect energies.
* [How many energies verify a proposal?](finite-shift-probes.md) gives
  sharp worst-case counts for checking upper bounds when the marked
  bulk is known. Allowing a high order chosen for the proposal gives
  $d^2+1$ energies in general and $2d$ for rational proposals. A
  consistent determinant sign lowers the rational count to $2d-1$.
* [When does a shorter list suffice?](finite-shift-criterion.md)
  gives an exact criterion for an individual proposal. It also
  explains why one exact energy can identify any circle, while
  one upper bound singles out only some rational radii.

### Relation to earlier work

The energy column is the **vonorm map modulo $n$** in Oishi-Tomiyasu
[Definition 2](https://arxiv.org/pdf/2506.08934#page=3). Her Theorems 1
and 2 give a stronger unlabelled result in rank three, using the sorted
order-three entries. Here the rank is arbitrary and the additive labels
are part of the measurement. The order-two problem for the energy alone
is the Conway–Sloane conjecture discussed by Dutour Sikirić and Kummer
[§5](https://arxiv.org/pdf/2102.11139#page=7). Our proof uses the gap
between two and three and does not resolve that conjecture.

Möller and Rayhaun [Proposition 2.6 and Theorem 5.21](https://arxiv.org/pdf/2410.18166)
connect rational equivalence of even lattices, Witt classes and
orbifolds. The [chiral test](finite-shift-chiral.md) explains how to
obtain the required quadratic group directly from marked twists.

### Verification and scope

The following results are machine-checked in Lean.

| Result | Declaration |
| --- | --- |
| Existence of short generators, one-sided comparison and unique energy lift | [`ChargeSpectrum.IsLevelSpectrum.exists_detected`, `IsDetected.exists_hom_of_tests`, `IsLevelSpectrum.existsUnique_isometry`](../../TNLean/Algebra/ChargeSpectrum.lean) |
| A full-size elementary abelian group at an odd prime acts by shifts, given its lattice action and fixed-character embedding | [`ChargeSpectrum.exists_prime_orbit_mod`](../../TNLean/Algebra/ChargeOrbit.lean), [`card_mul_card_fixedPoints_lt`, `shifts_of_full_card`](../../TNLean/Algebra/ChargeShiftRank.lean) |
| The shift class and reflection phases determine the anomaly for a reflection coset | [`IsReflectionCoset.Junction.exists_rephasing`](../../TNLean/MPS/FundamentalTheorem/OperatorGroup/ReflectionJunction.lean), [`isMulCoboundary₃_div_iff`, `anomalyClass_eq_iff`](../../TNLean/MPS/FundamentalTheorem/OperatorGroup/ShiftReflection.lean) |
| Exact spin from its residue for a perfect, self-dual pairing | [`ChargeSpectrum.IsLevelSpectrum.existsUnique_isometry_of_spin`](../../TNLean/Algebra/ChargeSpin.lean) |
| A phase matching lifts to a marked bulk isometry for any positive level | [`ChargeSpectrum.spin_eq_iff_exists_bulk_isometry`](../../TNLean/Algebra/ChargeBulk.lean) |
| Bulk and minima classify vertex powers and signs | [`ChargeSpectrum.IsLevelSpectrum.bulk_iff_vertexProducts`](../../TNLean/Algebra/ChargeVertex.lean) |
| Agreement on some finite-index sectors is rational isometry of the chiral quadratic spaces | [`ChargeSpectrum.IsChiralFrame.common_products_iff_equivalent`](../../TNLean/Algebra/ChargeSectors.lean) |
| Chiral support and twists recover discriminant torsion and the phase on it | [`ChargeSpectrum.spin_constant_iff`, `chiral_recovery`](../../TNLean/Algebra/ChargeChiral.lean) |
| Projective characters, twists and braiding from the endpoint cocycle | [`ChargeSpectrum.FluxSection.existsUnique_bulk`, `twist`, `mutual_phase`](../../TNLean/Algebra/ChargeJunction.lean) |
| Finite physical recognition of a bulk label at a calibrated junction | [`MPOTensor.Rectangle.readsPhase_iff_short`, `readsJunction_iff_unique_bulk`](../../TNLean/MPS/Operator/Boundary/ChargePatch.lean) |
| One-sided cost bounds on balanced probes imply full product agreement | [`ChargeSpectrum.IsRealCharge.exists_vertexProducts_of_probes`](../../TNLean/Algebra/ChargeProbes.lean) using [integral extension](../../TNLean/Algebra/ChargeFrame.lean) and [balance](../../TNLean/Algebra/ChargeBalance.lean) |
| Equivalent linear condition for a competing metric on a fixed real space | [`ChargeSpectrum.IsGeneralizedMetric.admitsDescent_iff`](../../TNLean/Algebra/ChargeDeformation.lean) using the [commutator](../../TNLean/Algebra/ChargeMetric.lean) |
| Fourier decomposition of physical interventions and their products | [`MPOTensor.Rectangle.ShiftCut.component_eq_sum`, `component_product`](../../TNLean/MPS/Operator/Boundary/ChargeTwist.lean) |
| Sign reversal on a direct summand iff spin parity agrees | [`ChargeSpectrum.isPartialFlip_iff`](../../TNLean/Algebra/ChargeParity.lean) |
| From a rank plateau to the finite shift law, from a supported endpoint to its phase, and from calibrated twined traces and residues to the unique isometry | [`MPOTensor.Rectangle.ShiftCut.ofRankEqSucc`, `response_eq_singleton_iff`, `existsUnique_isometry_of_twinedTrace_eq`](../../TNLean/MPS/Operator/Boundary/ChargeTwist.lean) |

The Lie-group reduction, continuum CFT, modular and categorical arguments,
microscopic model,
quantitative estimates and examples are mathematical arguments in these
notes. In particular the Lean transfer theorem takes the energy calibration
and spin residues as hypotheses. It does not establish a scaling limit.

Reproduce the checks from the repository root, with the pinned Lean
toolchain and Python 3.11 or later with SymPy 1.14.

```sh
scripts/lake_build_locked.sh -- lake build TNLean.Algebra.ChargeChiral \
  TNLean.Algebra.ChargeParity TNLean.Algebra.ChargeSectors \
  TNLean.Algebra.ChargeDeformation TNLean.Algebra.ChargeShiftRank \
  TNLean.MPS.FundamentalTheorem.OperatorGroup.ShiftReflection \
  TNLean.Algebra.ChargeProbes TNLean.MPS.Operator.Boundary.ChargePatch
python3 docs/new-results/check-finite-shift-spectra.py
```

The [exact checks](check-finite-shift-spectra.py) are independent
illustrations of the formulas and include failure cases.
