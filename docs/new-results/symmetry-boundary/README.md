# Which charges must become gapless?

On a qubit chain let each flipped spin cost one, and allow only
operators that preserve parity. The cheapest physical excitation
costs one. The cheapest excitation a symmetric operator can make
from the all-zero state costs **two**. Two separated flips are
allowed even when one is forbidden. Conversely, a gapless neutral
mode can coexist with a positive cost to change parity.

Can we tell which charges have arbitrarily cheap excitations by
looking at the ground state? For finite fusion chains we propose a
[necessary and sufficient rule](classification.md).

## Read the state first

A site carries an object $X$ of a finite unitary fusion category
$\mathcal C$, with $d_X>1$. Some power contains every simple object.
The symmetric observables on $n$ sites form
$B_n=\operatorname{End}_{\mathcal C}(X^{\otimes n})$. Allow fixed
blocking. Use a bounded periodic finite-range Hamiltonian in this
chain and a pure periodic ground state. No matrix product assumption
is made on that state.

A charge in $\mathcal U=Z(\mathcal C)$ can sometimes end on the
state without changing its representation. Collect **all** these
endings, including multiplicities and their products, in the
absorption algebra $A$. [Periodicity and purity](locality.md) make
it commutative in the braided sense. After adjoining the endings
there are two kinds of simple lines.

* A **local** line is invisible away from its endpoint on both
  sides. These are the residual charges $\mathcal R=\mathcal U_A^0$.
* Other lines can leave a detectable string on one side. Both kinds
  together form the right modules $\mathcal T=\mathcal U_A$.

Write $e_a$ for the bottom of the infinite-chain energy spectrum
in sector $a$, using the same local Hamiltonian and the vacuum as
energy zero. For each connected commutative Q-system $A$ the allowed
tables of finite thresholds obey just three rules.

$$
 \boxed{\quad e_a\ge0,\qquad e_z=0\ (z\in\mathcal R),\qquad
      e_c\le e_a+e_b\ (c\subset ab).\quad}
$$

The zero need not be an eigenvalue. With nontrivial residual order
and finite vacuum dimension, the neutral spectrum and **each**
residual spectrum fill $[0,\infty)$. A finite set of ordered
vacua cannot explain this. Other lines can stay massive, even
when their fusion [does not split off an independent system](dyon.md).

## Three ideas behind the rule

1. [Fuse far apart](charged.md). The fraction of squared norm that
   survives projection to one specified copy of $c\subset ab$ tends
   to $d_c/(d_a d_b)$. No allowed channel loses all the amplitude.
2. [Swap two copies](residual.md). Insert a local charge and its
   dual while swapping a long interior. A positive threshold would
   suppress the overlap with every exterior operation exponentially
   in the buffer width. Optimize the exterior. The information cost
   then counts correlations between the interior and the buffers.
   Even an extensive entropy contribution cancels in that difference.
3. [Build a model](classification.md). Mobile particles give the
   chosen costs. Nested pairs remove unwanted ways of ending charge
   lines. Identifying their common residual order leaves exactly
   $A$. For each $A$ one state works for all its allowed tables.

## Can we open a gap continuously?

Fix a list of charges to keep above a **uniform** positive
threshold and a limit on the number of physical vacuum sectors.
[The path theorem](paths.md) gives a second proposed rule. Keep
the allowed absorption algebras and join any two related by
inclusion. Two vertices admit continuously connected microscopic
representatives exactly when they lie in one component. One
can reach a gapped representative if the component contains a
Lagrangian algebra. The path includes a continuous choice of pure
symmetric state.

In a [four-point example](four.md) a gapped endpoint meets
every individual charge test and has one vacuum. To get there
continuously requires **two** physical sectors somewhere along
the way. This is why the products of charge endings matter.

There is also a [directed version](persistent.md) if a charge must
stay massive from the time it becomes massive. Two distinct
algebras can have exactly the same list of soft charges. In a
[second example](reverse.md) forgetting some charge endings
while retaining that list lets us open a gap with one vacuum.

A failed boundary test has a [finite certificate](local_certificate.md).
One needs symmetric local expectations, the interaction and the
marked algebra data. Success of a finite test alone cannot establish
a gap. [The Ising example](ising_test.md) takes just one bond.

## Reading by question

| Question | Argument |
|---|---|
| What must be supplied about a matrix product operator? | [Open interval test](intervals.md), [exterior maps](exterior.md), [path recovery](recovery.md) |
| Is the physical gap the symmetric gap? | [Transfer and vacuum count](infinite.md), [sharp examples](examples.md), [split cut](cut.md) |
| What does a finite boundary measure? | [Disk and protected window](disk.md), [fixed bands](spectrum.md), [open models](open_models.md) |
| How much degeneracy is forced? | [Single end](corners.md), [rings](minimum.md), [twists](twists.md), [duality orbits](orbits.md) |
| What can charge measurements see? | [Independent register](control.md), [soft sectors](soft.md), [two-copy signal](readout.md), [momentum](momentum.md) |
| What can change continuously? | [Paths](paths.md), [fixed resolution](resolution.md), [matching](matching.md), [finite groups](groups.md) |
| What hides at infinity? | [Entropy and half-chain duality](duality.md) |
| What happens in critical examples? | [Temperley–Lieb–Jones](tlj.md), [finite levels](strip.md), [speed](speed.md), [sectors](tlj_sectors.md), [Heisenberg ring](xxx.md) |

[Chatterjee–Wen, §II](https://arxiv.org/abs/2205.06244) pose the
boundary question. [Evans–Jones, §5](https://arxiv.org/abs/2507.05185)
supply the state framework and anomaly obstructions. These notes
present paper arguments for [#11724](https://github.com/LionSR/TNLean/issues/11724).
[Sources and checks](checks.md) separate prior work and Lean proofs
from the proposed deductions. A phase classification and the recovery
of local junctions from periodic traces alone remain outside the result.
