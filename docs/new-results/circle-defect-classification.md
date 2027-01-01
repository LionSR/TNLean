# What can every finite symmetry tell us about one boson?

Take an ordinary compact free boson of radius $R$ with self-dual radius
one. Include every finite family of internal topological lines under
the [sewing assumptions](#the-experiment) below. In particular the
lines can be noninvertible and need only preserve the stress tensors.

**The complete collection of unmarked symmetry topological orders
forgets how a number factors.** Write

$$
 N(R)=
 \begin{cases}
 ab & R^2=a/b,\quad a,b\text{ coprime positive integers},\\
 \infty & R^2\text{ irrational}.
 \end{cases}
$$

Two such collections agree exactly when $N$ agrees. For example
$R^2=6$ and $R^2=3/2$ give the same collection. Their local theories
differ. At order three the least nonzero shift cost is $1/6$ at
the first point and $2/3$ at the second. In fact this one extra
number determines the whole local circle theory up to T-duality.

This separates two readings of Chatterjee, Ji and Wen. They discuss
long-range correlations of local operators and, in symmetric systems,
of local **symmetric** operators [§II, before (5)](https://arxiv.org/pdf/2212.14432#page=4).
Compare their use of symmetric sectors [§IV, after (69)](https://arxiv.org/pdf/2212.14432#page=20).
The radii above have distinct slowest decay exponents but agree on
a common invariant algebra, including its products. The distinction
survives in CFT, without a choice of lattice energy units.

Their qualification about a *collection* in
[§III, (26)–(28)](https://arxiv.org/pdf/2212.14432#page=13) is
also important. Even cyclic shifts give bulks of arbitrarily large
total quantum dimension. We compare the finite part of that proposal.

## Three comparisons

The following table is the result for nonsquare rational $R^2=a/b$.
A rational CFT can have irrational $R$. The example $R=\sqrt{6}$ is
of this kind.

| Data kept | Complete invariant |
| --- | --- |
| All local fields, their products and both stress tensors | $R^2$ up to taking the reciprocal |
| Set of all finite symmetry bulks, up to braided equivalence | $ab$ |
| Same set after allowing all anyon condensations | Squarefree part of $ab$ |
| Existence of matching invariant fields for some finite symmetries | Squarefree part of $ab$ |

Changing $6$ to $3/2$ preserves the last three answers. Changing $6$
to $24$ preserves just the last two. Changing $6$ to $10$ changes
all four. A squarefree product of $s>0$ different primes yields
$2^{s-1}$ different local theories with exactly the same bulks, by
putting each prime into the numerator or the denominator. The same
count holds for $s$ distinct prime factors with arbitrary positive
exponents. Each prime power must stay together.

Here is how to see the middle row by hand. At $6$ the duality line
has dimension $\sqrt6$. Fusing it with its reverse gives the six
shifts that are invisible on charges $(m,w)$ with $6\mid m$.
Every finite family with a noninvertible line contains those six
shifts. In particular it contains the order-two translation. Gauging
that translation halves the radius and changes the squared radius
to $3/2$. The bulk survives this operation. In the reverse direction
every family with a noninvertible line contains the dual order-two
shift. Families with only invertible lines already agree. The
argument forgets the choice of gapped boundary in each bulk.

One can read the six back without finding the boundary. Look for a
bulk with a simple excitation of nonintegral quantum dimension.
The **smallest total quantum dimension** of such a bulk is $12$.
In general it is $2ab$ on this branch.

## The experiment

Here are the precise hypotheses for the classification. We work in a
unitary system of circles and internal defects with the following
ordinary properties.

1. Lines are objects of a semisimple rigid unitary system with
   associative fusion, adjoints, finite-dimensional junction spaces,
   finite decompositions and simple identity lines. We include
   summands and all physical topological junctions. We use the same
   assumptions for the interfaces below. A line $X:R\to S$ acts
   by a bounded operator $D_X$ intertwining the two Virasoro algebras.
   Composition, adjoints and sums of lines act accordingly. A loop
   on the vacuum has the positive quantum dimension. On a finite
   fusion category boundedness follows already from the finite fusion
   algebra acting by adjoint-preserving representations on energy
   spaces.
2. On a rectangular torus the temporal trace of $D_Y^\dagger D_X$,
   for parallel interfaces $X,Y$, equals the spatial trace after
   exchanging cycles, with nonnegative state multiplicities. The
   spatial weight-zero multiplicity is $\dim\operatorname{Hom}(Y,X)$.
   We require convergence at positive temperatures. These hypotheses
   apply also after composing with any ordinary shift. The
   [thermal proof](circle-defect-lines.md) specifies the two
   consequences actually used.
3. Include the usual internal symmetry lines and the standard
   finite-shift gauging interfaces, their reverses and their products
   with T-duality. The exact matrices required are
   [given below](circle-defect-lines.md#the-comparison-interfaces).
   At the self-dual circle include the ordinary left and right
   $SU(2)$ symmetries. These hypotheses do not stipulate that the
   listed lines exhaust the simples.

For every **full finite fusion subcategory** $\mathcal C$ of internal
lines take the bulk $Z(\mathcal C)$, its Drinfeld centre. Denote by
$\mathcal B(R)$ the set of braided equivalence classes of these bulks.
Count a bulk once. There is no marking by a particular Lagrangian
algebra, an embedding, or a partition function on its gapless boundary.
Let $\downarrow\mathcal B(R)$ also allow passage to local modules over
connected commutative separable algebras, iterated finitely many
times. Equality of these downward closures is cofinal agreement
in the condensation order.

For the invariant-field comparison, allow a different choice of
$\mathcal C$ on each circle. A vector invariant under $\mathcal C$
is one on which $D_X$ acts by its vacuum scalar for each simple $X$.
Compare the invariant sectors with their vacuum, both stress tensors
and products. Unlike the comparison of bulks, this asks about
operators on the gapless boundary itself.

## Why these are bulk and boundary data

Here is the dictionary for (26)–(28) of Chatterjee, Ji and Wen.
When using an actual defect theory with the usual tube action,
let $F:Z(\mathcal C)\to\mathcal C$ forget the half-braiding. The
space with seam $a$ on the ring has the decomposition

$$
 \mathcal H_a=\bigoplus_z
   \operatorname{Hom}_{\mathcal C}(Fz,a)\otimes\mathcal V_z .
$$

This is the standard symmetry decomposition of Lin, Okada,
Seifnashri and Tachikawa
[§4, (4.9)–(4.10)](https://arxiv.org/pdf/2208.05495#page=18).
The first factor is the finite junction space at the gapped boundary.
The second carries the gapless spectrum at the other boundary.
In particular the untwisted torus function pairs the vector of
sector series with the multiplicities of the canonical gapped
boundary, by taking $a=1$. This is precisely the comparison that
can change on transporting a category to another circle.

Vacuum sewing says $\dim(\mathcal H_a)_0=\delta_{a,1}$ for simple
$a$. Thus the only sector with a vacuum must have $Fz=1$.
Its half-braiding on a simple line $x$ is a scalar, and a loop
around that vacuum multiplies by $d_x$ times this scalar or its
inverse, according to orientation. The loop value is $d_x$. Hence
the scalar is one for all $x$ and the sector is the bulk unit.
This is the sense of **1-condensed** here. With modular covariance
the hot fraction of the series for any $z$ is then
$S_{z,1}=d_z/\operatorname{Dim}\mathcal C$, by exchanging cycles
and taking the cold limit. Compare (4.33) of the same paper,
which includes the junction multiplicity. In particular the trivial
sector retains a positive fraction. The
[direct projector proof](circle-defect-lines.md#one-generic-primary-tests-common-invariant-fields)
needs only the two-line sewing tests.

We do not assume that every decomposition of a scalar modular
function comes from such a faithful physical category. The boundary
conditions in the experiment and the graded spaces above explain
the scope of the comparison. The set of centres need not contain
every possible condensation of each of its members. This is why
we also give the answer after taking the downward closure in (28).

## The complete statement

For any positive $R,S$, under the hypotheses above,

* $\mathcal B(R)=\mathcal B(S)$ exactly when $N(R)=N(S)$.
* The downward closures agree exactly when the two radii belong
  to the same row of the next table and the entry in that row agrees.
* Matching invariant fields for some two choices of finite symmetry
  exist exactly when $S/R$ or $SR$ is rational. Even just matching
  the joint Virasoro spectra of these two invariant sectors is
  equivalent to that condition.
* All local fields agree exactly when $R=S$ or $R=1/S$.

| Radius | Invariant of the downward closure |
| --- | --- |
| $R^2$ irrational | One class for all these radii |
| $R^2=a/b$ rational but not a rational square | Squarefree part of $ab$ |
| $R=p/q$ rational in lowest terms, $n=pq$ | Four classes given by $n\le3$, $n=4$, $n=5$, $n\ge6$ |

The last row records which exceptional rotation groups can occur
after condensation. The first row gives a failure of the invariant
field test even with every finite bulk included. For example take
$R^2=\sqrt2$ and $S^2=\sqrt3$. Both collections coincide but neither
$S/R$ nor $SR$ is rational. Conversely the radii $1$ and $4$ have
matching invariant fields while their downward closures differ.

For all circles the smallest nonzero rescaled shift cost at order
three is $\min(R^2,R^{-2})$. The cost fixes the radius up to
T-duality and hence all the products, by the
[finite shift theorem](finite-shift-spectra.md). The shifts can be
[recognized from the lines](finite-shift-recognition.md) even at
the self-dual point.

## Four consequences

| Question | Result |
| --- | --- |
| Can the gapless sector vector repair the invariant? | Even the [whole vector and invariant products](circle-defect-sectors.md) for every nonpointed finite family give the same classification by $N$ on rational CFTs. This adds annular sewing. |
| How large must a common bulk be? | For every rational value among $S/R$ and $SR$, multiply the reduced numerator by the denominator. The [possible sizes](circle-defect-sizes.md) are the positive multiples of at least one of those numbers. |
| Can we recover a rational circle without energy measurements? | Given the two continuous shift axes and a simple noninvertible, [one binary answer per prime after the first](circle-defect-measurements.md) suffices. |
| Can one finite symmetry remove all invariant primaries with $0<\Delta\le2$? | [Exactly at rational squared radius](circle-defect-gaps.md). The sharp optimum concerns the invariant sector of local fields. |

## Where the proof lives

1. [A thermal test for the lines](circle-defect-lines.md) proves
   completeness of the comparison lines from positivity and the
   Virasoro decomposition. A separate, shorter argument proves the
   assertion about invariant fields.
2. [Transport of a finite family](circle-defect-bulks.md) proves
   the bulk and condensation statements, starting with all
   irrational radii. For [rational radii](circle-defect-rotations.md)
   transport to the self-dual point and use finite rotation groups.
3. [Shifts and reflections](finite-shift-reflections.md) gives the
   common invertible anomaly and physical MPO tests, including the
   choice of endpoint. [A lattice experiment](finite-shift-lattice.md)
   realizes the local fields and the extra energy measurement.

This comparison is about ordinary compact-boson CFTs and their
sewn internal lines. It leaves open extensions by other topological
systems, noncompact lines with continuous spectra and arbitrary
interfaces lacking these trace properties. It does not identify
lattice regulators up to finite-depth circuits.

## Proof status and reproduction

The classification here is a mathematical argument under the
explicit hypotheses. Two points in the proof are particularly
sensitive to them. The mixed spatial traces have to be nonnegative.
The compositions with a gauging interface must admit finite
decompositions in the same system. Torus functions lacking these
properties are outside the result.

| Part | Status |
| --- | --- |
| Simple line detected by positive probes, bounded mass, limiting moments and a mean-square lower bound | [Lean proof of the analytic implication](../../TNLean/Algebra/ChargeThermal.lean) |
| One shared regular weight, the finite-temperature obstruction and detection with exceptional errors | [Lean proofs](../../TNLean/Algebra/ChargeCircle.lean) in `ChargeSpectrum.Circle`, particularly `exists_regular_iff`, `rational_relation_of_thermal_weight` and `exists_match_of_sewing` |
| Testing every rectangular lattice with one charge | [Lean proof of the index obstruction](../../TNLean/Algebra/ChargeWitness.lean) |
| Rotation classes from characters through twice the group order | [Lean proof using power sums](../../TNLean/Algebra/ChargeRotation.lean) |
| Transport of neutral vectors and a quantitative bound | [Lean proof from finite decompositions](../../TNLean/Algebra/ChargeTransport.lean) |
| Reconstructing the factors from short physical tests | [Lean proofs of the prime arithmetic](../../TNLean/Algebra/ChargeAxes.lean) and [the absorption test](../../TNLean/MPS/Operator/Boundary/ChargeAbsorption.lean) with vacuum and stabilizer inputs |
| Identifying the spectral input by Virasoro decomposition and cycle exchange | [Argument here](circle-defect-lines.md) |
| Detecting the reflection extension of a shift anomaly | [Lean proof for junctions](../../TNLean/MPS/FundamentalTheorem/OperatorGroup/ShiftReflection.lean) |
| Transport, classification of unmarked centres and condensation obstructions | [Mathematical proof](circle-defect-bulks.md) using the cited category theorems |
| Order-three measurements reconstructing the local bosons | [Proof and Lean entry points](finite-shift-spectra.md) |

The [finite checks](check-circle-defects.py) include negative
controls and the counts in the [gap table](circle-defect-gaps.md).
To run from the repository root use the pinned Lean toolchain
and Python 3.11 or later with SymPy 1.14.

```sh
scripts/lake_build_locked.sh -- lake build TNLean.Algebra.ChargeWitness \
  TNLean.Algebra.ChargeRotation TNLean.Algebra.ChargeTransport \
  TNLean.MPS.Operator.Boundary.ChargeAbsorption \
  TNLean.MPS.FundamentalTheorem.OperatorGroup.ShiftReflection
python3 -B docs/new-results/check-circle-defects.py
```
