# A gap seen through a symmetry

Why is it hard to read a gap from symmetric measurements? On a qubit
chain, let each flipped spin cost one unit of energy and allow only
operators that preserve parity. The cheapest physical excitation costs
one. The cheapest excitation that can be made from the all-zero state
by a symmetric operator costs **two**. Two separated flips are allowed
even though one is forbidden.

We ask the same question for matrix product operator (MPO) symmetry.
Several charges may fuse in more than one way, and the symmetry line
may have no inverse. There are two problems. Can a cheap excitation
disappear when projected to a chosen fusion channel? Can a finite set
of ordered vacua account for all the low levels?

**The result in brief.** Under the assumptions below the projection
retains a calculable positive fraction. A gap above finitely many
vacua exists for the physical model exactly when it exists for the
symmetric observables. The sizes of the gaps and the number of vacua
can differ. Nontrivial residual topological order precludes either gap.

## The model and what is measured

A site carries an object $X$ of a finite unitary fusion category
$\mathcal C$. After fixed blocking $X$ contains every simple charge.
Symmetric operators on $\ell$ sites form
$B_\ell=\mathrm{End}_{\mathcal C}(X^{\otimes\ell})$. Write $B$ for
their infinite chain. A physical basis consists of paths in a
finite indecomposable unitary right module $\mathcal M$ for $\mathcal C$.
The symmetry lines are its module endofunctors. Their common
topological bulk has charges in the center $Z(\mathcal C)$.

The [open MPO test](intervals.md) checks this description on **every**
interval with finitely many tests. It needs endpoint readings, adjoints
and a specified physical support. One layer of the proposed MPO
suffices even if its stacks require unbounded memory. The reference
category, paths, junctions and transport across a twisted seam are
inputs. Periodic traces alone do not give these data.

For a pure state $\omega$ of $B$, count the independent ways each
bulk charge $z$ can be absorbed. Precisely, count intertwiners from
the representation with $z$ added back to the original representation.
With these multiplicities the charges form an algebra $A_\omega$.
Use the **whole** algebra. Set
$D=\sum_{a\ \mathrm{simple\ in}\ \mathcal C}d_a^2$.
For a pure state invariant under a fixed shift power the algebra is
[braided commutative](locality.md). The residual order then has
dimension $D^2/d(A_\omega)^2$. It is trivial exactly when
$d(A_\omega)=D$.

## The gap on the infinite line

Take a bounded periodic finite-range Hamiltonian in $B$ and a pure
periodic ground state. Energies refer to local excitations completed
in the state's Hilbert space, with the ground energy set to zero.
For a physical path model use the state extended by the canonical
conditional expectation onto $B$. This specifies the state being
compared even in a broken phase.

* [Gap transfer](infinite.md) holds in both directions for a gap
  above a finite vacuum space. If the symmetric gap is $g$, the
  physical gap is at least $g/n_*$, with $n_*$ a finite return
  length. The number of physical vacua equals
  $\dim\mathrm{Hom}_{Z(\mathcal C)}(L,A_\omega)$, where $L$ is
  the physical boundary algebra. The maps here are maps of objects.
* If the symmetric vacuum space is finite and **the residual order
  is nontrivial**, the two spectra are both $[0,\infty)$. In
  particular the low energies are bulk excitations. A trivial
  residual order does not guarantee a gap.

### Two calculations explain why

**Fuse far apart.** Include the fields the state can already absorb.
Put two remaining simple charges $Y,V$ far apart. The fraction of
squared norm that survives projection to one specified copy of
$Z\subset YV$ tends to

$$
                         \frac{d_Z}{d_Y d_V}.
$$

[The calculation](charged.md) only needs the moving charge to be on
one specified side of the spectator. If $n$ copies of $Y$ first
return to the vacuum, a charged excitation of energy $e$ would give
a neutral one of energy $ne$. The projection has positive weight
and the vacuum overlap vanishes, so $ne\ge g$. The initial qubit
example attains equality. [It is sharp for every return length](examples.md).
The same argument adds spectral energies in any allowed channel.
Small positive neutral energies therefore fill the positive half-line
by taking sums and limits.

**Cut once.** With a physical gap, a local correction of mismatched
paths lets us apply the spin-chain split theorem. Now the two halves
have separate representation labels. Let $P_{ij}$ count occurrences
of a left and right pair, keeping only occupied rows and columns.
Let $M_a$ count how adding charge $a$ changes the left label.
For $R=\sum_a d_a M_a$, [opening a charge at the cut](cut.md) gives

$$
  d(A_\omega)=\mathrm{tr}(P^{\mathsf T}RP)
          \ \ge\ \mathrm{tr}(R)\ \ge\ D .
$$

Keep the diagonal terms for the first inequality. For the second,
$R/D$ is a nonzero projection by the fusion rules. This rules out a
gap for nontrivial residual order.

### Which boundary does the state select?

[Remove an interval](exterior.md). All operators commuting with the
symmetric observables to its left and right can be expanded using
local charge tensors and the maps that absorb them. The same formula
between two different representations describes changes of sector.
For a gapped state the recovered algebras give a [physical path
boundary on each interval](recovery.md). Every such boundary occurs
after fixed blocking. This classifies the inclusion of observable
algebras and leaves the detailed many-body state undetermined.

## What can a finite sample establish?

The finite and infinite arguments are independent. A finite ring may
have a tiny splitting of two ordered vacua. An open sample may have
soft end modes.

* **Actual boundary Hamiltonian.** The [disk construction](disk.md)
  puts the symmetric action, with specified ends or twists, on a
  gappable Levin–Wen boundary. The constrained spectra agree exactly.
  If the term norms at each site sum to at most $J$, a penalty
  $\Delta>16J+W$ per violation protects the entire window through
  $E_1+W$ in the ambient system for large sizes. Additional levels
  can occur higher up.
* **Test every fixed band.** Suppose states of energy $E_1+o(1)$
  converge in the bulk to a pure $\omega$ with $d(A_\omega)<D$.
  Then [every fixed $r$](spectrum.md) satisfies
  $E_{r+1}-E_1\to0$. No periodicity or exact matrix product ground
  state is assumed. This excludes a gap above finitely many ordered
  levels. Growing exact degeneracy is still possible.
* **Count the cost of symmetry breaking.** A [single endpoint](corners.md)
  gives the least nonzero module rank $p$ of the symmetry category as a lower
  bound on the number of collapsing levels. This holds on the
  [untwisted ring](minimum.md) if the vacuum lies at $E_1+o(1)$, or
  [over all twists](twists.md) without this requirement. The numbers
  are one for $\mathrm{Rep}(S_3)$, two for Fibonacci and three for
  Ising. [Dualities](orbits.md) can exchange phases and raise the cost.

**Application.** For the critical [Temperley–Lieb–Jones chains](tlj.md)
at every integer $k\ge2$, the bulk spectrum fills $[0,\infty)$. On
long open chains the vacuum block alone has arbitrarily many levels
within any fixed resolution of any prescribed excitation energy.
This uses [D. E. Evans's charge calculation](https://arxiv.org/abs/2611.27892)
and does not give a scaling rate.

## Status and sources

[Chatterjee–Wen, §II](https://arxiv.org/abs/2205.06244) pose the
correspondence. [Evans–Jones, §5](https://arxiv.org/abs/2507.05185)
already give the state framework, sector count and anomaly obstruction.
The Hamiltonian implications above are proposed paper deductions.
[Sources and checks](checks.md) distinguish the parts checked in
Lean, the finite diagnostics and the external results used. This
addresses [#11724](https://github.com/LionSR/TNLean/issues/11724)
for the specified fusion chains. The classification of arbitrary
periodic MPO tensors remains open.
