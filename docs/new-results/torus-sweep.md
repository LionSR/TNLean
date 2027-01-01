# How to compare two states that pass different tests

Two vectors $x,y$ have a visible overlap. The first passes local
tests near a seam and the second passes local tests away from it.
Each can have large total energy. Can their overlap certify the
existence of a low-energy state? Can that state still be used to
read a distant marginal?

Both answers are yes under explicit finite conditions. The main
point is that a filter can be split in two **exactly**. This permits
one estimate on the bra and a different one on the ket.

## A check on two spins

Put $a_0=|1\rangle\langle1|\otimes I$ and
$a_1=I\otimes |1\rangle\langle1|$. Let
$x=|0+\rangle$, $y=|+0\rangle$, with
$|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$. Both have total energy
$1/2$ for $a_0+a_1$. But $a_0x=a_1y=0$ and
$\langle x,y\rangle=1/2$.

The two gates $g_i=\sqrt{I-a_i}=I-a_i$ commute.
Their product is the ground projector $|00\rangle\langle00|$.
Applying it to $y$ produces $z=|00\rangle/\sqrt2$.
The resulting energy is zero and $\langle x,z\rangle=1/2$ exactly.
The first spin changes on conditioning. The second does not, since
the initial ket was a product. This is the role of mutual information
in the estimate below.

## 1. Make a low-energy vector

Take positive contractions $a_i$. Each fails to commute with at most
$d$ others. Colour the graph of noncommuting pairs with $d+1$ colours.
Use one commuting layer per colour, with the gates $g_i$ above, and
call the product $D$. Set $K=D D^\dagger$. Let
$E_S(v)=\langle v,(\sum_{i\in S}a_i)v\rangle$.

Two estimates suffice.

* **Output energy.** For every unit or subunit $y$ and $t\ge1$,
  $E_{\rm all}(K^t y)\le(d+1)^2/t$. QICLean's
  [positive-contraction detectability lemma](https://github.com/LionSR/QICLean/blob/b377c35bc73a54198eeb635bb6d02d31f84430dd/QICLean/Analysis/Projection/PositiveContractionDetectability.lean)
  bounds the energy after the final $D$ by $(d+1)^2$ times the
  squared norm lost in that pass. This is at most the loss in the
  last round. The loss per round decreases since
  $\|v-K^2v\|^2\ge0$ expands to
  $\|v\|^2-2\|Kv\|^2+\|K^2v\|^2\ge0$.
* **Disturbance.** For any subword $M$ of $K^t$ containing only
  labels in $S$ we have $\|v-Mv\|^2\le 2tE_S(v)$, also for
  $M^\dagger$. The single step
  $\|v-g_i w\|^2\le\|v-w\|^2+\langle v,a_i v\rangle$ follows from
  positivity of $1-g_i$ on $v-w$ and $g_i\ge g_i^2=1-a_i$.
  Telescope. Each label occurs at most $2t$ times.

No common zero vector or gap is needed here.

## 2. Split the ordered product

Give each label a nonnegative integer coordinate $f(i)$. Effects
commute whenever the coordinate difference exceeds $g$. For example,
the coordinate can measure distance from a seam. Choose two sets of
labels satisfying

$$
 S\supseteq\{i:f(i)<b+2t(d+1)g\},\qquad
 T\supseteq\{i:f(i)\ge b\}.
$$

Then $K^t=MN$ with $M$ using only $S$ and $N$ using only $T$.
To see this, number the layers from right to left starting at one.
In layer $j$ keep indices below $b+jg$ on the left. Move the others
to the right. Any gate crossed by a moving gate either belongs to
the same layer or has coordinate smaller by more than $g$.

Suppose $\|x\|\le1$, $\|y\|=1$ and $E_S(x),E_T(y)\le\eta$.
Write

$$
 \epsilon=(d+1)^2/t,\qquad \delta=\sqrt{2t\eta}.
$$

The constructed vector $z=K^t y$ obeys

$$
 E_{\rm all}(z)\le\epsilon,\qquad
 |\langle x,z-y\rangle|\le2\delta,\qquad
 \|z-My\|\le\delta .
$$

Indeed $M^\dagger x$ and $Ny$ are within $\delta$ of their inputs.
If $|\langle x,y\rangle|\ge r+2\delta$ with $r>0$, the resulting
Rayleigh quotient is at most $\epsilon/r^2$.

## 3. Use the reverse sign

Consider a second experiment with effects $a'_j$ on another system
and errors $\epsilon',\delta'$. Suppose the two comparisons are
related by the operator bounds

$$
 \gamma(I-P)\le\sum_i a_i+(\beta-e)I,\qquad
 (-e/\kappa-\alpha)I\le\sum_j a'_j .
$$

Here $P$ is a projection, $\gamma,\kappa>0$, and
$\alpha,\beta\ge0$. For square sizes in ratio $k$, one would take
$\kappa=k^2$ and $e$ proportional to the ground energy difference
between the larger square and $k^2$ copies of the smaller one.

A reverse overlap of at least $r'+2\delta'$ gives
$-e\le\kappa(\alpha+\epsilon'/(r')^2)$. Therefore

$$
 \|z-Pz\|\le\tau,\qquad
 \tau=\sqrt{\frac{\epsilon+\beta+
          \kappa(\alpha+\epsilon'/(r')^2)}{\gamma}} .
$$

## 4. Read a distant marginal

Let the tests in $S$ operate within $U$. On a disjoint region $J$
suppose $P O P=\langle u,Ou\rangle P$ for every local test $O$.
This allows arbitrary multiplicity in spectator registers. Take
$|\langle x,y\rangle|\ge r+2\delta+\tau$. Then

$$
 \|\rho_J(u)-\rho_J(y)\|_1
 \le \frac{4(\tau+\delta)+\sqrt{2I_y(J:U)}}{r^2}.
$$

The centered expectation on $My$ is a connected correlation of
$O$ and $M^\dagger M$ in $y$, bounded by $\sqrt{2I_y(J:U)}$ for
a contraction $O$. Replacing $My$ by $Pz$ costs at most
$4(\tau+\delta)$ since the centered observable has norm at most
two. Compress the test to $P$ and divide by $\|Pz\|^2\ge r^2$.
Take the supremum over all contractions.

The bound is dimension independent. If $d=O(s^2)$, $g=O(s)$ and
$t=s^8$, the needed width is $O(s^{11})$ and the output energy bound
is $O(s^{-4})$. At fixed surviving overlaps and gap, the trace error
is $O(s^{-2})$ provided both experiments obey these scales and the
remaining budget, information and shift errors decay faster than any
inverse power of $s$.

## Scope and proof map

This gives a finite criterion for the comparison in
[the square-size problem](torus-square-comparison.md). It supplies the
filter itself. The two sets of local effects, their spectral lower
bounds, and the seam vectors must still be constructed from the
interaction. In particular the [weak join](torus-preparation.md)
gives an overlap and locality data. It does not on its own provide
both experiments or prove convergence over all sizes.

Build `TNLean.PEPS.Approximation.TorusSweep.Pair`. Declarations
below are in `TNLean.PEPS.TorusSweep`.

| Step | Lean declarations |
| --- | --- |
| One check and arbitrary subwords | `gate_step`, `Effects.sublist_defect`, `Complete.subword_star` |
| Detection and repeated passes | `detect`, `last_loss`, `filtered_energy` |
| Geometry | `Degree.layers`, `separate`, `separate_power` |
| Two-sided matrix element | `filtered_element`, `bridge`, `BandTests.filter` |
| Variational and orthogonality tests | `BandTests.variational`, `BandTests.orthogonal` |
| Conversion to physical matrices | `checks_action`, `checks_support`, `sector_bound` |
| Marginals | `condition`, `sector_agrees`, `marginal` |
| Compare two experiments | `BandTests.reverse`, `BandTests.pair` |
