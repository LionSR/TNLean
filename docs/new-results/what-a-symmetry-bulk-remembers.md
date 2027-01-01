# What does a symmetry bulk remember?

A circle of radius $R$ is the simplest test of a proposal by
[Chatterjee, Ji and Wen, §III](https://arxiv.org/pdf/2212.14432#page=13).
How much of a gapless system can we identify from all its emergent
symmetry topological orders?

**For a rational compact boson, the finite symmetry bulks determine
a product. The local fields also know the ratio.**

## One example in four steps

1. Write the squared radius as a reduced fraction $R^2=a/b$.
2. Keep every finite symmetry category, including noninvertible lines.
   Its bulk is the Drinfeld centre. Forget which boundary was used.
3. The resulting set of bulks knows exactly $ab$. Thus $6/1$ and
   $3/2$ agree. This uses the [stated sewing tests](circle-defect-classification.md#the-experiment).
4. Put one third of a unit of momentum or winding into the ring.
   Multiply the smaller scaling dimension by $18$. The answer
   is $\min(a/b,b/a)$, giving $1/6$ and $2/3$.
   This one number fixes the theory up to exchanging momentum and
   winding.

**Try the arithmetic.** A charge $(m,w)$ contributes
$(m^2/R^2+w^2R^2)/2$ to the scaling dimension. Substitute
$(1/3,0)$ and $(0,1/3)$. The same distinction is visible with
no twist at all. A scalar primary of dimension $\Delta$ has a
two-point function with its conjugate proportional to
$|x|^{-2\Delta}$. The slowest decay
exponents for nonconstant fields are $1/6$ and $2/3$.

**Why can the bulks still agree?** Keep the charges with even
momentum at the first radius. They match the charges with even
winding at the second by
$(m,w)\mapsto(m/2,2w)$. This is gauging the half-turn. Any finite
family containing a noninvertible simple at the first radius already
contains that half-turn, because fusing that line with its reverse
gives six shifts including it. The same holds for the dual half-turn
in the reverse direction. Thus each such family can change its
boundary this way while retaining its bulk. The invertible families
already agree.

**Try it with one bit instead.** Keep both continuous shift axes.
Choose a simple noninvertible line $X$ and sixth-turn shifts
$U,V$ along the two axes. At $6/1$ one of them fixes $X$. At $3/2$
neither does. A single equation tests both possibilities at once.

$$
             X(1-U)(1-V)=0.
$$

Expand the product to get $X+XUV=XU+XV$.
A [one-site calculation](circle-defect-measurements.md) explains
why it works.

## Three experiments that can give different answers

| What you identify | What to compare |
| --- | --- |
| Which symmetry topological orders are available? | The [set of centres](circle-defect-classification.md). Allowing further condensation loses even more information. |
| Can some finite symmetries leave identical invariant fields? | Check whether the ratio or product of the radii is rational. At $6$ and $3/2$ the [possible bulk sizes](circle-defect-sizes.md) are all multiples of two or three. |
| Do all local fields and their products agree? | On a circle compare the cheapest third twist. For several bosons compare [two short columns](finite-shift-spectra.md#the-test-by-hand). |

In this example the [gapless sector series](circle-defect-sectors.md#a-vector-you-can-write-by-hand)
are entries in one six-by-six array for both theories. Changing the
gapped boundary changes which six entries are added. This is how
identical sector data can give different local physics.

**Why use an open string?** The two columns for several bosons are
energy and phase, with the same twist labels in both. A closed ring
can hide an endpoint phase because its other end supplies the inverse.
On a three-state clock, $U|j\rangle=|j+1\rangle$ and
$Z|j\rangle=\exp(2\pi i j/3)|j\rangle$. Commuting $U^{-1}$ past $Z$
reveals the missing cube root of unity. An
[open MPO](finite-shift-lattice.md#read-the-anomaly-with-two-open-intervals)
does exactly this. The [inverse theorem](finite-shift-spectra.md#why-order-three-works)
explains why those two columns fix the products even for arbitrarily
many bosons.

## Where the assumptions enter

A bulk, a gapped boundary specifying the symmetry lines, and a
gapless boundary carrying the low-energy states play different roles.
The circle result counts all **finite full** symmetry categories in a
unitary system with ordinary two-line cycle exchange, vacuum sewing
and the standard gauging interfaces. It includes continuous shifts
through all their finite subgroups. Even the cyclic shift groups
have unbounded order. This is a classification of CFTs within this
family. It makes no assertion about a finite circuit between lattice
Hamiltonians.

For proof status see the [circle table](circle-defect-classification.md#proof-status-and-reproduction)
and the [Lean entry points](finite-shift-spectra.md#verification-and-scope).
For Ising, Potts and Fibonacci see the
[separate controls](finite-shift-defects.md#controls-from-critical-chains).
