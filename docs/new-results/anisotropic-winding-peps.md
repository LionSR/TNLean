# Anisotropic winding states and a logarithmic gap obstruction

For integers $m>n\ge1$, put $m$ even and $n$ odd labels on a horizontal
bond and $m+n$ even and $m-n$ odd labels on a vertical bond. The bare $\mathbb Z_2$ average
on the four half-edges at a site projects onto even total parity.
For $(m,n)=(2,1)$ this gives horizontal and vertical bond dimensions
$3,4$ and a rank-$74$ projector in dimension $144$.

On the square torus of side $L\ge3$, its translated labelled plaquette
parent has precisely four independent winding states. Let $H$ be any
Hermitian sum $\sum_i h_i$ with **this exact ground space**, with terms
on sets $S_i$ of at most $r$ sites and $\sum_i\|h_i\|\le J L^2$. Put

$$
 a=n/m,\quad b=(m-n)/(m+n),\quad
 k=(1-a^2)/(2a),\quad c=1/k,\quad
 \eta=\frac1{2(1+4k)(1+k)} .
$$

Given the finite periodic Ising product specified below, Lean proves
for every such $H$ and every nonnegative lower bound $\Delta$ on its gap

$$
 \Delta\le\frac{4(1+c)^2r^2J}{\eta\log L}
 \qquad\text{if}\qquad
 \eta\log L\ge 2(\eta\log 8+2).
$$

The threshold depends only on the multiplicities. Diameters, commutation,
frustration freeness and translation invariance of $H$ play no role.
The bound is deliberately coarse. It rules out a uniformly gapped endpoint
with this ground space. It leaves larger ground spaces open.

**Status.** The Lean implication starts from an exact identity of two
finite sums and products near a single coupling. Lean proves the
derivatives, harmonic estimate and gap inequality. The product identity
is external. The sharper leading coefficient of the variance in the
[paper-gap note](../paper-gaps/spc11_critical_isometric_peps.tex) remains
analytic. [#11654](https://github.com/LionSR/TNLean/issues/11654) tracks
the remaining work.

## From four closures to one periodic spin law

[Schuch, Pérez-García and Cirac, arXiv:1010.3732v3, Eq. (20) and
Sec. III.C.2](https://arxiv.org/abs/1010.3732v3) discuss gapped
isometric representatives with arbitrary positive multiplicities.
Use their bare group sum divided by two. Both sign representations
contain both irreducibles. In the incidence basis the site matrix
is diagonal with ones precisely on the even records, so its rank
in the example is $(3^2 4^2+1^2 2^2)/2=74$. The multiplicity factors
in [Schwarz et al., arXiv:1211.4050v1, Eqs. (1)–(2)](https://arxiv.org/abs/1211.4050v1)
would cancel the colour weights here. That construction is outside
this argument.

Keep the native bond alphabets in the [nonuniform parent theorem](../../TNLean/PEPS/ParentHamiltonian/Torus/Labelled/TorusLabelledNonuniformParent.lean)
for [SCP10, arXiv:1001.3807v3, Theorems 5.7 and 5.9](https://arxiv.org/abs/1001.3807v3).
It gives kernel dimension four and the span of the four twisted
closures. Each physical record specifies the two labelled endpoints
at every bond. Unless both endpoints agree and every site is even,
its amplitude vanishes. Otherwise it has amplitude one times the
two signs picked up across the seams. The signs depend only on
the two winding parities. Hence the kernel lies in the span of
the four uniform sums $\Psi_w$ of coloured records at fixed winding.
Dimension four gives equality and independence. The same argument
in Lean includes $L=2$ with both parallel bonds retained.

In winding zero, the two parity fields are exactly

$$
 h(u)=s(u)-s(u-e_y),\qquad v(u)=s(u)-s(u-e_x)
$$

for periodic dual spins in $\mathbb Z_2$. Integrating a row and
then each column gives a potential, unique up to constant shift.
These are the [same finite difference lemmas](../../TNLean/PEPS/Examples/ColouredCurrent/Periods.lean)
used for the [nine-state construction](coloured-current-peps.md).
Let $H_s,V_s$ count the nonzero values of $h,v$. Every even edge has
$m$ or $m+n$ possible colours, and every odd edge has $n$ or $m-n$.
Thus for $N=L^2$, $W_s=a^{H_s}b^{V_s}$ and **every** real test $f$
of the parity field,

$$
  2\sum_\sigma|\Psi_0(\sigma)|^2 f(\operatorname{read}\sigma)
    =[m(m+n)]^N \sum_s W_s f(h,v).
$$

The factor two counts global shifts. The constant test gives the
norm. The ordinary untwisted tensor contraction sums all four
winding sectors. Only the zero winding sum gives this periodic law.

## The one external identity

Take $t=ae^u$, $z=ae^{-u}$ for real $u$ near zero. The precise
hypothesis `Weights.PeriodicProduct` is

$$
 Y(u):=\sum_s t^{H_s}(1-z)^{V_s}(1+z)^{N-V_s}
       =\frac{(2a)^N}{2}F(u).
$$

For $1\le j<2L$ write $x_j=\sin(\pi j/(2L))$ and

$$
 q_j(u)=\operatorname{arsinh}\sqrt{k^2 x_j^2+(1-x_j^2)\sinh^2 u}.
$$

Let $P_o^+,P_o^-$ be the products over odd $j$ of $2\cosh(Lq_j)$ and
$2\sinh(Lq_j)$ respectively. Use nonzero even $j$ for $P_e^\pm$. Then

$$
 F=P_o^++P_o^-+2\cosh(Lu)P_e^+-2\sinh(Lu)P_e^- .
$$

To check the translation, use [Hobrecht and Hucht,
arXiv:1803.10155v3](https://arxiv.org/abs/1803.10155v3) for the
homogeneous ferromagnet on a square torus with periodic spins in
both directions. Their discussion following (2.38) permits both
parities of the lengths. By (2.24), $t=e^{-2K_\parallel}$,
$z=\tanh K_\perp$, so $z^*=(1-z)/(1+z)=e^{-2K_\perp}$.
The critical condition (3.19) is $t=z$. In (4.2) use (2.34),
$t_\pm=(t\pm t^{-1})/2$ and likewise for $z$. Then
$(\cosh\gamma_j-1)/2=\sinh^2 q_j$ and $\gamma_j=2q_j$.
At $j=0$ the half-dispersion is $|u|$. The sign in (4.9)
converts $\operatorname{sgn}(t-z)\sinh(L|u|)$ to $\sinh(Lu)$.

The Boltzmann partition function is
$e^{N(K_\parallel+K_\perp)}Y(u)/(1+z)^N$.
Equations (2.3), (4.8) and (4.9) give it as
$(2\cosh K_\parallel\cosh K_\perp)^N(2z/(1+t_+))^{N/2}F/2$.
Since $(1+z)e^{-K_\perp}\cosh K_\perp=1$,
$2e^{-K_\parallel}\cosh K_\parallel=1+t$ and $tz=a^2$,
the cleared prefactor is $(2a)^N/2$. The factor $1/4$ in the
paper-gap note refers to loops with one global spin fixed.

## The checked estimate

At $u=0$ the weights of $Y$ are $(1+a)^N W_s$. The log derivative
of a summand is $A_s-Na/(1+a)$ with $A_s=H_s+cV_s$, since
$a/(1-a)+a/(1+a)=c$. Its second log derivative is
$-V_s a/(1-a)^2+(N-V_s)a/(1+a)^2\le N$.
Summing ordinary derivatives gives $(\log Y)''\le\operatorname{Var}_W A+N$.

For a nonzero mode put $x=x_j$, $y=L\operatorname{arsinh}(kx)$.
The first derivative vanishes. The second log derivative of its factor is

$$
 \frac{L(1-x^2)}{kx\sqrt{1+(kx)^2}}
 \begin{cases}
   \sinh y/\cosh y & (+),\\
   \cosh y/\sinh y & (-).
 \end{cases}
$$

By the addition law $\sinh y\ge Lkx$. Since $\cosh y\le1+\sinh y$,
both ratios are at least $Lkx/(1+Lkx)$. Every summand is nonnegative.
In either parity take $j=2i+1$ or $2i+2$ for $0\le i<\lfloor L/8\rfloor$.
Then $Lx\le4(i+1)$ and $x\le1/2$, so each contribution is at least
$\eta N/(i+1)$. Thus each nonzero-mode product has second log
derivative at least $R=\eta N(\log L-\log 8)$.

At zero the first three terms in $F$ are positive and stationary.
The even-plus zero factor adds a nonnegative curvature. The signed
last term vanishes with zero second derivative. As $P_e^-\le P_e^+$,
$|F'|\le LF$ and $F''\ge RF$. Comparing the two derivatives of
the finite identity now yields

$$
 \operatorname{Var}_W A\ge R-2N .
$$

The proof in Lean works directly with values and ordinary derivatives
and never takes a logarithm at a zero of a signed factor.

Read $A$ on the physical records using just the anchored horizontal
and vertical labels. Dividing by $1+c$ gives a sum of one-site
contractions. Its centered action on $\Psi_0$ is orthogonal to
$\Psi_0$ by the moment identity and to the other three states by
disjoint support. The existing [diagonal fluctuation inequality](../../TNLean/PEPS/ParentHamiltonian/Gap/DiagonalFluctuations.lean)
gives the unconditional finite bound

$$
 \Delta\operatorname{Var}_W A
 \le (1+c)^2\sum_i 2|S_i|^2\|h_i\|.
$$

This proves the stated gap estimate. The finite Ising product and the
underlying loop physics are known. The argument here supplies the
explicit reduction for all exact parents and an elementary lower bound
sufficient for the obstruction.

## Reproduction

All files are in [`TNLean.PEPS.ColouredCurrent.Anisotropic`](../../TNLean/PEPS/Examples/ColouredCurrent/Anisotropic).
The following are the main declarations under that namespace.

| Files | Declarations |
| --- | --- |
| Site, Winding | `Weights.isGIsometric_tensor`, `Weights.rank_smallest`, `Weights.closure_eq_sum`, `Weights.kernel_eq` |
| Moments, Gap | `Weights.moment_identity`, `Weights.norm_zero_winding`, `Weights.gap_mul_variance_le` |
| SecondOrder, Modes | `Jet.unique`, `Jet.prod`, `TorusIsing.mode_jet` |
| Harmonic, TorusProduct | `TorusIsing.sum_lower`, `TorusIsing.periodic_jet` |
| SpinProduct, Obstruction | `Weights.tilted_jet`, `Weights.PeriodicProduct`, `Weights.variance_lower`, `Weights.gap_le_inverse_log` |

The locked entry-point build and changed-module build passed locally.
The axiom audit found only `propext`, `Classical.choice` and `Quot.sound`
in all 44 public theorems. Run from the repository root with the
pinned Lean toolchain and cache.

```sh
scripts/lake_build_locked.sh TNLean.PEPS.Examples.ColouredCurrent.Anisotropic.Obstruction
node docs/paper-gaps/checks/spc11_critical_isometric_peps.js
python3 - <<'PY' | lake env lean --stdin
from pathlib import Path
import re
print("import TNLean.PEPS.Examples.ColouredCurrent.Anisotropic.Obstruction")
for p in sorted(Path("TNLean/PEPS/Examples/ColouredCurrent/Anisotropic").glob("*.lean")):
    src = p.read_text()
    scope = re.search(r"^namespace (Jet|Weights|TorusIsing)$", src, re.M)[1]
    for name in re.findall(r"^theorem (\w+)", src, re.M):
        print("#print axioms TNLean.PEPS.ColouredCurrent.Anisotropic." + scope + "." + name)
PY
```

### Exact finite check

This Python 3 check evaluates the cleared identity on all $2^9$ periodic
spin configurations at $e^u=4/5,1,5/4$. For $L=3$ the repeated half-angle
sines let us square the factors in pairs, using the triple-angle
formulas. The only unpaired nonzero mode has $x=1$. All arithmetic
is rational, including the signed zero mode. The printed zero-winding
mass, mean and variance are `14999904 1304/643 3970844/413449`.

```python
from itertools import product
from fractions import Fraction as Q

hlegs, vlegs = (0, 0, 1), (0, 0, 0, 1)
assert sum((t + r + b + l) % 2 == 0
           for t, r, b, l in product(vlegs, hlegs, vlegs, hlegs)) == 74
def walls(s):
    h = sum(s[i] != s[(i-3) % 9] for i in range(9))
    v = sum(s[i] != s[i - 1 if i % 3 else i + 2] for i in range(9))
    return h, v
pairs = [walls(s) for s in product(range(2), repeat=9)]
Z = A = A2 = 0
for h, v in pairs:
    w = 2**(9-h) * 3**(9-v)
    z = h + Q(4, 3)*v
    Z += w
    A += w*z
    A2 += w*z*z
print(Z // 2, A/Z, A2/Z - (A/Z)**2)

a, k = Q(1, 2), Q(3, 4)
for r in (Q(4, 5), Q(1), Q(5, 4)):
    def square(x2, plus):
        d = k*k*x2 + (1-x2)*((r - 1/r)/2)**2
        if plus:
            return 4*(1+d)*(1+4*d)**2
        return 4*d*(3+4*d)**2
    op = square(Q(1, 4), True) * 2 * Q(5, 4) * (1+4*k*k)
    om = square(Q(1, 4), False) * 2 * k * (3+4*k*k)
    ep = square(Q(3, 4), True) * (r**3 + r**-3)
    em = square(Q(3, 4), False) * (r**3 - r**-3)
    spin = sum((a*r)**h * (1-a/r)**v * (1+a/r)**(9-v) for h, v in pairs)
    assert spin == (2*a)**9 * (op + om + ep - em) / 2
```
