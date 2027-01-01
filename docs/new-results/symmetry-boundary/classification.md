# Which charge gaps can a microscopic chain realize?

**Start with a hand calculation.** Suppose the charges are
$0,1,2$ modulo three. Give one particle of grade one cost one and
one of grade two cost three. Two distant grade-one particles are
a cheaper source of grade two. The true thresholds cannot be
$(0,1,3)$. The table $(0,1,2)$ is possible. If grade one can cost
arbitrarily little, grade two must be cheap too.

For charges with several possible fusion outcomes, one might expect
a loophole. Could the projection to the cheaper channel lose all
its amplitude? A second subtlety has no counterpart in this price
calculation. Some charges can move through the state without leaving
a detectable line. Locality forces them to be cheap, even if the
fusion inequalities alone would allow a positive cost.

## A necessity and realization theorem

Let $\mathcal C$ be a finite unitary fusion category. Set
$\mathcal U=Z(\mathcal C)$. Take the symmetric observable chain
$B(I)=\operatorname{End}_{\mathcal C}(X^{\otimes |I|})$, with
$d_X>1$ and some positive power of $X$ containing every simple.
Allow a fixed finite blocking. Use a bounded finite-range periodic
interaction and a pure periodic ground state.

The first datum is the full absorption algebra $A$ of the state.
Write
$$
        \mathcal T=\mathcal U_A,\qquad \mathcal R=\mathcal U_A^0 .
$$
The objects of $\mathcal T$ are right modules, allowing a line
detectable on one side. Those in $\mathcal R$ are local modules,
whose action is unchanged by double braiding. The second datum is
the bottom $e_a$ of the energy spectrum in each simple
$a\in\mathcal T$. Use the same [local commutator](charged.md) in
all sectors, with vacuum energy zero.

**Paper theorem.** The possible pairs $(A,e)$ are exactly the following.

* $A$ is a connected commutative Q-system in $\mathcal U$.
* On the simple right modules, the finite real numbers $e_a$ obey
  $$
       \boxed{\quad
        e_a\ge0,\qquad
        e_a=0\quad(a\in\mathcal R),\qquad
        e_c\le e_a+e_b\quad(c\subset a b).
       \quad}                                                  \tag{1}
  $$

Take data up to identification of the algebra and the resulting
module labels. For **each** allowed $A$, one can use the same
period, state and local spaces for all its tables. The construction
has a simple ground vector in the symmetric GNS representation and
no zero eigenvectors in any other simple sector. It can be made to
have **exact spectrum $[e_a,\infty)$** in each sector. This last
choice includes a neutral gapless mode. Even in its absence the
residual sectors in (1) have zero thresholds.

Thus nontrivial residual order forces low-energy spectral support
even in each individual residual sector. The freedom in (1) concerns
other lines. With $A=\mathbf1$ every charge is residual. With $A$
Lagrangian the residual category is trivial, and all fusion-compatible
nonnegative tables with vacuum threshold zero occur.

## Four steps in the proof

1. [Locality](locality.md) makes $A$ commutative. [Separation in
   each fusion channel](charged.md) gives positivity and the
   inequalities. The [two-copy argument](residual.md) gives the
   vanishing condition. No entropy assumption is used.
2. Think of the desired one-sided lines as particles. A
   [dilute gas](particles.md) for **any fusion category** gives each
   particle its chosen mass. Its vacuum absorbs a Lagrangian algebra.
3. [Nested pairs](arches.md) give a complementary chain. It absorbs
   only the unit, for **any** finite unitary fusion category.
   A [random pair label](tags.md) on each pair proves purity and a weighted
   loop removes every nontrivial charge.
4. [Join the chains](gluing.md) by identifying the two copies of
   the residual order. This leaves precisely the prescribed $A$.
   Mixing with a residual charge cannot change a threshold, by
   (1) and rigidity. A [local change of sites](sites.md) returns the
   model to the given chain. The argument also supplies [finite
   samples with selected ends](open_models.md).

The [zero-set classification](soft.md) describes the additional
information that can be compressed into a subalgebra of $A$.
The static algebra by itself does not determine which of the
remaining charges cost positive energy.

For the related question of opening a gap continuously, see
[the path criterion](paths.md). It uses the algebra visible at a
fixed energy resolution, keeping a uniform floor on specified charges.

## Scope

The result classifies thresholds in the stated family of fusion
chains. It does not classify phases under perturbation, ensure
conformal invariance or relativistic dispersion, prescribe a
rate on a periodic ring, or identify spectra with multiplicity.
The state is part of the data. Distinct infinite-volume ground
states of a single Hamiltonian can give different sectors. The
nested-pair Hamiltonian specifically needs a state selection, for
which we give open end terms. The proof uses a microscopic action
with labels and junctions. No converse reconstruction of that action
from unmarked periodic MPO traces is implied.

The operator-algebraic and categorical arguments are paper proofs.
See [checks and sources](checks.md) for the parts verified by Lean
and for prior results. No priority claim is inferred from the code.
