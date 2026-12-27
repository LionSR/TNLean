# A bare cyclic projector with an exponentially slow winding-sector parent

On a square torus of side $n\ge2$, take a virtual $\mathbb Z_9$
representation with four trivial characters and one copy of each other
character. Use the same representation in both directions. Its bare
group-average tensor has bond dimension $12$, physical dimension $12^4$
and rank $2376$. Its canonical labelled plaquette parent has exactly
**81 ground states**, one equal-amplitude vector per winding.

Let $H=\sum_i h_i$ be Hermitian on this physical space, with **exactly**
that ground space. Let $S_i$ be the support used for $h_i$ and let
$\Delta$ be a gap above the ground space. For any centered nonzero
eigenfunction of the critical nine-state spin Swendsen–Wang update
with eigenvalue $1-\varepsilon>0$, Lean proves

$$
  \Delta\ \le\
  2\varepsilon\sum_i 144^{2|S_i|}\|h_i\|.
  \tag{1}
$$

In particular, for $|S_i|\le k$ and $\sum_i\|h_i\|\le Jn^2$, the
classical torus slowdown theorem gives $\Delta\le C(k,J)n^2e^{-cn}$
for all sufficiently large $n$. The supports may be disconnected.
Translation invariance and frustration freeness of $H$ are unnecessary.
The classical theorem is external. The finite inequality (1) and kernel
identification are checked in Lean. This is an upper bound only.

## Which isometric point?

[Schuch, Pérez-García and Cirac, arXiv:1010.3732v3, Eq. (20)](https://arxiv.org/abs/1010.3732v3)
use the group sum on top, bottom, left and right legs with unitary
representations containing all irreducibles. They describe commuting
gapped parents at the isometric point and in Sec. III.C.2 argue for
changing multiplicities within commuting Hamiltonians. Here we divide
the group sum by nine to make it a projector. This scalar leaves the
block images unchanged. The result rules out a uniformly gapped endpoint
with this exact canonical space and the stated interaction bounds.
It also rules out a commuting projector parent under those conditions,
since a sum of commuting orthogonal projectors has integer spectrum.

The multiplicities matter because each matched label survives as a
distinct physical record. The filters $(d_\alpha/m_\alpha)^{1/4}$ in
[Schwarz et al., arXiv:1211.4050v1, Eqs. (1)–(2)](https://arxiv.org/abs/1211.4050v1)
cancel this multiplicity in the squared bond weights for this abelian
model. The conclusion concerns the unfiltered Eq. (20). It leaves open
larger ground spaces and does not apply to the regular representation
with equal multiplicities. The [full-rank Potts tensor](hidden-spin-peps.md#6-exponential-slowdown-at-a-first-order-transition)
has $D=9$, $d=9^4$ and a unique canonical ground state. The anisotropic
rank-74 $\mathbb Z_2$ example in [#11654](https://github.com/LionSR/TNLean/issues/11654)
is a separate question.

## The tensor and its winding basis

More generally let $a:V\to\mathbb Z_q$ be surjective, $q\ge1$. Write
$\chi_g(x)=\exp(2\pi i gx/q)$. The bond representation is diagonal with
entries $\chi_g(a(j))$ for $j\in V$. Orthogonality of the characters
gives linear independence of the group matrices by restriction to one
label of each charge. This gives semi-regularity. In top, right, bottom,
left order the site projector retains precisely the records

$$
  a(t)-a(r)-a(b)+a(l)=0.
$$

Indeed these are the diagonal entries where the average character is
one, and all others vanish. Number all four-leg records, including the
forbidden ones, as an orthonormal physical basis. For $q=9$, take
$V=\mathbb Z_9\sqcup\{1',2',3'\}$ with $a(x)=x$ on the first summand
and zero on the second. The character trace is $12$ at the identity
and $3$ elsewhere. The trace of the projector gives its rank
$(12^4+8\cdot3^4)/9=2376$.

Write $u=(x,y)\in(\mathbb Z_n)^2$. With horizontal and vertical outgoing
labels $z_h,z_v$, the full site record is
$(z_v(u),z_h(u),z_v(u-e_y),z_h(u-e_x))$. Put $h=a\circ z_h$,
$v=a\circ z_v$ and $\partial_i f(u)=f(u)-f(u-e_i)$. The constraints
and period pair are

$$
   \partial_y v=\partial_x h,\qquad
   p=\left(\sum_x v(x,-1),\ \sum_y h(-1,y)\right).
$$

Let $\psi_p$ have amplitude one on all conserved labelled records of
period $p$ and zero elsewhere. Distinct labels give distinct physical
records, and the period supports are disjoint. Inserting diagonal group
elements $g,b$ on the two seams multiplies a conserved record by
$\chi_g(p_1)\chi_b(p_2)$. Hence every twisted closure lies in the span
of the $q^2$ vectors $\psi_p$.

Use the sum of the translated orthogonal projectors **onto the complements**
of the labelled $2\times2$ block images, retaining parallel bonds at
$n=2$. The existing [labelled torus classification](../../TNLean/PEPS/ParentHamiltonian/Torus/Labelled/TorusLabelledParentGroundSpace.lean)
(Section 5 of [Schuch, Cirac and Pérez-García, arXiv:1001.3807v3, Theorems 5.7 and 5.9](https://arxiv.org/abs/1001.3807v3))
identifies the kernel with the span of commuting-pair closures. Its
dimension is the number of simultaneous conjugacy classes of commuting
pairs, here $q^2$. Thus the containment above is equality, and all
$\psi_p$ are nonzero and independent. We reuse that classification.
The explicit winding vectors let us test the gap above the whole space.

## How the critical Potts law arises

Focus on the zero-period records $X$. There is a dual spin
$s:(\mathbb Z_n)^2\to\mathbb Z_9$ with $h=\partial_y s$ and
$v=\partial_x s$. To see this, integrate $v$ along $y=-1$ using the
first zero period. Summing the conservation equation over $y$ shows
that every column sum of $h$ equals the second period, zero. Integrate
$h$ up each column with the previously fixed values on $y=-1$.
Conservation propagates the horizontal differences from that row.
Any two such potentials differ by a constant. The construction works
over any abelian group, including composite cyclic groups.

Take the uniform law on compatible pairs $(s,z)$ of spins and labelled
records. The map $(s,z)\mapsto(z,s(0,0))$ is a bijection onto
$X\times\mathbb Z_9$. For fixed $s$, each dual edge has one closed
label of the required difference. Equal endpoints allow three further
open labels. Hence the spin weight is

$$
  W(s)=4^{\#\{\text{equal-spin bonds}\}},\qquad
  \sum_s W(s)=9|X|.
$$

This is the critical periodic nine-state Potts law since $4=1+\sqrt9$.
Conditionally on $s$, equal-spin bonds open independently with probability
$3/4$ and the others stay closed. Given the open set $\omega$, every
compatible spin assignment has precisely $3^{|\omega|}$ lifts, so
each connected component independently takes a uniform spin.

For a real spin test $f$ put $b(\omega)=\mathbb E[f\mid\omega]$ and
$Pf(s)=\mathbb E[b\mid s]$. This is one full discrete Swendsen–Wang
spin update. Lean defines both conditional expectations as counting
sums on compatible pairs. The cluster interpretation follows from
the lift count above. Expanding the square and summing on each fiber gives

$$
  \sum_{(s,z)} (f(s)-b(\omega(z)))^2
   =\sum_s W(s) f(s)(f(s)-Pf(s)).
  \tag{2}
$$

The same labelled choices are possible after any constant shift of
$s$. Hence $Pf$ is shift invariant. If $Pf=(1-\varepsilon)f$ with
$\varepsilon<1$, $f$ itself descends to a function $F$ of the two
currents. In particular, the quotient retains this slow mode. Write
$F(z)$ for its value on a record and put $e(z)=F(z)-b(\omega(z))$.
Both sides of (2) have a factor of nine. Cancelling gives

$$
   \sum_{z\in X} e(z)^2=\varepsilon\sum_{z\in X} F(z)^2 .
   \tag{3}
$$

## A comparison for arbitrary supports

The key step is to close bonds **without changing their charges**.
For a support $S$ replace both outgoing labels at every site of $S$
by the unique closed labels of the same charges. Call the result
$C_S x$. It stays in $X$ and preserves $F$. If $x,y$ agree in their
outgoing labels off $S$, their closed versions have the same open set,
even if the exterior is disconnected. Therefore

$$
  (F(x)-F(y))^2\le 2e(C_Sx)^2+2e(C_Sy)^2 .
$$

Each ordered pair in this sum is recoverable from $C_Sx$ and the
outgoing pairs of $x,y$ on $S$. There are $12^2=144$ choices per
outgoing pair. Summing and using symmetry gives

$$
  \sum_{x,y\in X:\ x_{\mathrm{out},S^c}=y_{\mathrm{out},S^c}}
       (F(x)-F(y))^2
   \le 4\cdot144^{2|S|}\sum_{z\in X}e(z)^2 .
  \tag{4}
$$

Assume $\sum_s W(s)f(s)=0$ and $\sum_s W(s)f(s)^2>0$. The diagonal test
$F\psi_0$ is nonzero, orthogonal to $\psi_0$ by centering and orthogonal
to the other 80 vectors by disjoint supports. Thus it tests the gap
above the entire ground space. For completeness, expand
$2\langle F\psi_0,(H-E)F\psi_0\rangle$ using $H\psi_0=E\psi_0$
and its adjoint. The result is
$-\sum_{x,y\in X} H_{xy}(F(x)-F(y))^2$ in physical record coordinates.
Each term has entries of magnitude at most $\|h_i\|$, zero unless the
full physical records agree off $S_i$. This implies agreement of the
outgoing labels there. The [diagonal variational bound](../../TNLean/PEPS/ParentHamiltonian/Gap/DiagonalFluctuations.lean)
therefore bounds $2\Delta\sum_X F^2$ by the sum of (4) weighted by
$\|h_i\|$. Substitute (3) and divide by $2\sum_X F^2$ to get (1).

## External input and scope of verification

[Gheissari and Lubetzky, arXiv:1607.02182v3, Theorem 2, Eq. (1.3),
Remark 1.1 and Sec. 2.4](https://arxiv.org/abs/1607.02182v3) give
inverse Swendsen–Wang gap at least $c'e^{cn}$ for the critical periodic
square-lattice Potts model with integer $q>4$, assuming distinct
critical wired and free FK measures on the infinite square lattice.
[Duminil-Copin, Gagnebin, Harel, Manolescu and Tassion,
arXiv:1611.09877v2, Theorem 1.2(1)](https://arxiv.org/abs/1611.09877v2)
give that distinction for every $q>4$.

For $n\ge3$ the dual graph is the usual periodic square graph. The
spin update is a conditional expectation followed by its adjoint,
so is self-adjoint and positive semidefinite in $L^2(W)$. There is
positive probability to close all bonds and redraw every spin, making
the constant eigenspace simple. The real finite spectral theorem and
the cited gap bound supply a centered nonzero second eigenfunction
with $0<\varepsilon\le (c')^{-1}e^{-cn}<1$ for sufficiently large $n$.
This last passage and the two classical theorems are outside Lean.
The new finite steps are the explicit winding basis, the exact lift
and descent identities, and the local comparison with the spin update.

## Reproduction

The namespace is [`TNLean.PEPS.ColouredCurrent`](../../TNLean/PEPS/Examples/ColouredCurrent).

| Files | Key declarations |
| --- | --- |
| Characters, BareProjector | `bondRep_mem_unitary`, `semiRegular`, `site_apply`, `isGIsometric_site`, `rank_average` |
| Periods, Sectors, Nine | `exists_potential`, `shift_of_same_current`, `closure_eq_sum`, `kernel_eq`, `rank_nine`, `kernel_nine` |
| JointLaw | `sum_sample_spins`, `bijective_bonds_with_origin`, `sum_sample_bonds`, `exists_descended` |
| LocalComparison, Gap | `local_change_le`, `gap_current_le` |
| SwendsenWang | `sw_shift`, `sw_error`, `gap_le_sw` |

From the repository root with the pinned toolchain and cache, the
following build and axiom audit passed. All 40 public theorems use
only `propext`, `Classical.choice` and `Quot.sound`.

```sh
scripts/lake_build_locked.sh TNLean.PEPS.Examples.ColouredCurrent.SwendsenWang
python3 - <<'PY' | lake env lean --stdin
import re
from pathlib import Path
print("import TNLean.PEPS.Examples.ColouredCurrent.SwendsenWang")
for p in sorted(Path("TNLean/PEPS/Examples/ColouredCurrent").glob("*.lean")):
    for name in re.findall(r"^(?:@\[[^\]]+\] )?(?:theorem|lemma) (\w+)", p.read_text(), re.M):
        print("#print axioms TNLean.PEPS.ColouredCurrent." + name)
PY
```

### Exact check on the doubled-edge square

For $n=2$ keep both parallel bonds of each pair. Take $f$ to be the
number of agreeing horizontal pairs minus the number of agreeing
vertical pairs, each pair counted once. Here $9b$ sums the corresponding
signed entries, each $9$ for a connected pair and $1$ otherwise.
The following Python 3.10+ check verifies the rank, the ninefold quotient,
$Pf=(5/6)f$ pointwise and (2) with $\varepsilon=1/6$. It prints
`736776 81864 179712 2426112`, respectively the partition sum, the
number of labelled zero-period records, the unnormalized squared norm
and 81 times the unnormalized prediction error.

```python
from itertools import product
from collections import Counter

charges = [0] * 4 + list(range(1, 9))
assert sum((t - r - b + l) % 9 == 0
           for t, r, b, l in product(charges, repeat=4)) == 2376
edges = [(u, u ^ a) for a in (1, 2) for u in range(4)]
pairs = [(0, 1, 1), (2, 3, 1), (0, 2, -1), (1, 3, -1)]
b9 = {}
for m in range(256):
    c = list(range(4))
    for j, (u, v) in enumerate(edges):
        if (m >> j) & 1:
            c = [c[u] if i == c[v] else i for i in c]
    b9[m] = sum(a * (9 if c[u] == c[v] else 1) for u, v, a in pairs)
Z = mean = norm = err81 = 0
count = Counter()
for s in product(range(9), repeat=4):
    f = sum(a * (s[u] == s[v]) for u, v, a in pairs)
    current = tuple((s[u] - s[v]) % 9 for u, v in edges)
    count[current] += 1
    m = sum(1 << j for j, x in enumerate(current) if x == 0)
    w = 4 ** m.bit_count()
    Z += w
    mean += w * f
    norm += w * f * f
    sub, total = m, 0
    while True:
        r = 3 ** sub.bit_count()
        total += r * b9[sub]
        err81 += r * (9 * f - b9[sub]) ** 2
        if not sub:
            break
        sub = (sub - 1) & m
    assert 2 * total == 15 * w * f
assert len(count) == 729 and set(count.values()) == {9}
assert mean == 0 and norm > 0 and 6 * err81 == 81 * norm
print(Z, Z // 9, norm, err81)
```
