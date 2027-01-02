# A charged swap measures buffer purity

Here we prove the remaining estimate for [the direct purity test](purity.md).
The [general proof](residual.md) uses the same channels and a stronger exterior measurement.
After the extension, fix a simple central charge $z$ and write $Z=Fz$.
Take two identical independent copies. The charge pair is $(z,\bar z)$.
Its Hamiltonian is $K_z\otimes1+1\otimes K_{\bar z}$, by the product
rule on the local core. If the first threshold is $g>0$, the pair
has threshold at least $g$, and the opposite pair has nonnegative
energy. Thus [the propagation bound](buffer.md) applies.

Write $P_L=\sum_p\operatorname{Tr}(\rho_{L,p}^2)$ and similarly
$P_R$ in the [buffer notation](collars.md). We will show

$$
         P_L P_R\le C\left(e^{-\mu r/2}+e^{-gr/(8u)}\right)      \tag{1}
$$

for two length-$r$ buffers and $gr\ge2u$. Constants are independent
of the distance between buffers. Periods are absorbed in the blocking,
so $P_L=P_R$.

## Two finite maps and one exterior map

Choose an interior simple $a$ and an isometry $s:a\to b Z$ for a simple
$b$. On interior multiplicities the first field sends a copy of $a$
to a copy of $b$ by $s$. On the second use
$s^\sharp=(s^*\otimes1_{\bar Z})(1_b\otimes\operatorname{coev}_Z)$.
Swap the multiplicity indices. In other words on blocks $a,b$ use

$$
            V_a\otimes V_b\longrightarrow V_b\otimes V_a,
                 \qquad i\otimes j\longmapsto j\otimes i,
$$

with the two indicated fields, and set all other blocks to zero.
This gives a field $x$ localized on $I$ of norm at most
$\|s\|\|s^\sharp\|$, uniformly in both lengths.

Write $H_d$ for the multiplicity of the $d$ block of $D(J)$ in the
ground representation. It can be infinite dimensional. The vacuum
and charged spaces restricted to $D(J)$ have the respective forms

$$
 \begin{aligned}
    H&=\bigoplus_{a,d}V_a\otimes W_{ad}\otimes H_d,\\
    H_z&=\bigoplus_{b,e,d}
          V_b\otimes W_{be}\otimes U_{ed}\otimes H_d,\qquad
                   U_{ed}=\operatorname{Hom}(d,e Z).
 \end{aligned}
$$

Indeed the charged finite field module on $J$ has a right frame
for the entire correspondence. Tensor it with the restricted
representation. It sends the block space $\operatorname{Hom}(d,J)$
to $\operatorname{Hom}(d,JZ)$ by composition, which is an isometry
on the balanced tensor product and onto by the frame. Resolve $J$
into simples to obtain the second line.

For fixed $d$ choose orthonormal isometry bases $u:d\to e Z$ for
all $e$. Define $F_u:W_{ad}\to W_{be}$ by taking the $u$ component
of the extended first field. With
$S=(1_{L b}\otimes c^z_R)(1_L\otimes s\otimes1_R)$ this means

$$
             S f=\sum_{e,u} (F_u(f)\otimes1_Z) u,\qquad
                       \sum_{e,u}F_u^*F_u=1.                   \tag{2}
$$

The second equation uses $S^*S=1$. In the opposite direction use
the **basis** $u^\sharp:e\to d\bar Z$ and take its coordinate,
without silently assuming these are normalized isometries. The
second field gives the matrix $F_u^*$ in that coordinate. To check
this, for $h\in W_{be}$ take the sharp of
$(h^*\otimes1_Z)S f=\sum_u\langle h,F_u f\rangle u$. The left side
becomes $(f^*\otimes1_{\bar Z})S^\sharp h$. Sliding the cup through
$R$ gives
$S^\sharp=(1_{L a}\otimes c^{\bar z}_R)(1_L\otimes s^\sharp\otimes1_R)$
by the half-braiding identity for the cup. The scalar coefficients
are conjugated. This gives exactly the adjoint matrix. All coordinate
norms are bounded by constants from the finite category.

For each $d,e,u$ choose an exterior operator
$P:H_z\otimes H_{\bar z}\to H\otimes H$. In the first copy take the
$u$ coordinate and in the second take the $u^\sharp$ coordinate.
Exchange $H_d$ and $H_e$, leaving the full physical $J$ block
spaces unchanged. Use zero on the other blocks. This intertwines
$D(J)\otimes D(J)$, because it acts on the two multiplicity factors
**for entire blocks**, with no projection onto a particular $V_a$
inside a block. Its norm is bounded independently of $r,I$.

## Closing the swaps

The two-copy signal is exactly

$$
  \langle\Omega^{\otimes2},P T_x\Omega^{\otimes2}\rangle
         =\operatorname{Tr}(\rho_{be} F_u\rho_{ad} F_u^*).        \tag{3}
$$

For example write the $(a,d)$ component of the vacuum as
$\sum_{i,\alpha}|i,\alpha\rangle\,\xi_{i\alpha}$
on $V_a\otimes W_{ad}\otimes H_d$, and the $(b,e)$ component
as $\sum_{j,\beta}|j,\beta\rangle\,\zeta_{j\beta}$.
After exchanging $i,j$ and the two exterior vectors, their contractions
with the bra give
$\sum_i\langle\xi_{i\delta},\xi_{i\alpha}\rangle
=(\rho_{ad})_{\alpha\delta}$ and
$\sum_j\langle\zeta_{j\beta},\zeta_{j\gamma}\rangle
=(\rho_{be})_{\gamma\beta}$. Contraction with
$(F_u)_{\beta\alpha}\overline{(F_u)_{\gamma\delta}}$ gives (3).

## One identity instead of a sum over paths

Now take the long-interior limit at fixed $r$. In this paragraph
use the limiting densities of [the buffer calculation](collars.md).
By naturality $F_u$ is block diagonal in $p,q$ and acts as identity
on their ordinary multiplicity spaces. The two densities differ
on these blocks only by the dimension factors. Thus

$$
 F_u\rho_{ad} = w_u\rho_{be}F_u,\qquad
 w_u=\frac{d_a d_d}{d_b d_e},\qquad
 \boxed{\ \sum_{e,u}w_u\operatorname{Tr}(\rho_{be} F_u\rho_{ad} F_u^*)
       =\operatorname{Tr}(\rho_{ad}^2)\ } .                     \tag{4}
$$

The last equality is cyclicity of trace and (2). It uses the
**same weight on every buffer block** for a given channel.

Choose $p,q$ maximizing the two block purities. They account for
at least a fixed fraction of $P_L P_R$. Choose $a$ joining the right
unit component of $p$ to the left component of $q$, and
$d\subset p a q$. Choose $b$ admitting the above $s$, for example
a simple summand of $a\bar Z$ by rigidity. The central object is
nonzero on every component, since its half-braiding transports it
across each nonzero connecting object and the category is
indecomposable. All stated composable products of nonzero homogeneous
objects are nonzero by rigidity. A single copy of $d$ in $p a q$
already contributes

$$
 \left(\frac{d_a d_d}{D_0 d_p d_q}\right)^2
          \operatorname{Tr}(\rho_{L,p}^2)
          \operatorname{Tr}(\rho_{R,q}^2)
$$

to the right side of (4). The dimension factor is bounded below
uniformly since the category is fixed.

The number of summands depends only on the category. Each term is
bounded by [the exterior estimate](buffer.md), rescaled by the two
operator norms. This proves (1). Thus a positive threshold forces
**positive lower entropy density even at Rényi index two** and,
by [local energy comparison](residual.md), exponential growth in a
fixed energy window. A single-copy product correlation estimate
would not justify (3) for a sum of arbitrarily many matrix entries.
