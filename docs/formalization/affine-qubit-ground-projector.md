# A square lattice with superlinear ground-projector mutual information

On a full open square of side $b$ with a straight central cut, there are nearest-neighbor frustration-free Hamiltonians with local dimension eight and an absolute gap above the entire ground space for which
$$
I_{P/\operatorname{Tr}P}(A:B)=Lb/4\quad\text{bits}.
$$
The integer $L$ is unbounded along the family. The ground projector is a mixture of fully product vectors after normalization. Its two halves have orthogonal records of the same label. The construction is spatially inhomogeneous and uses finitely many local interaction types.

The pinned-chain kernel, the zero-energy output comparison, and its exact expectation on two output spinors are proved in [AffineQubitChain.lean](../../TNLean/MPS/Examples/AffineQubitChain.lean) and in the [product-state blueprint](../../blueprint/src/chapter/ch15_examples_product_states.tex). The gap, lattice construction, and entropy calculation are mathematical proofs in this note. [The exact finite check](../../scripts/check_affine_ground_projector.py) tests the spectral inequalities on small chains. On a two-layer 16-by-16 instance it also checks the binary rank of the complete system of classical constraints and enumerates all 256 distinct output records.

## A comparison with a controlled energy cost

Put $r=a=1/16$ and write $v(z)=(|0\rangle+z|1\rangle)/\sqrt{1+z^2}$. In each row of each half, order qubits from the outer edge toward the cut. Pin the first qubit to $|0\rangle$. On each ordered bond use the projector $h_c$ onto the line of
$$
|01\rangle-ac|00\rangle-r|10\rangle,\qquad c\in\{0,1\}.
$$
Contracting the constraint against the old spinor $v(z)$ pins the next spinor to $v(rz+ac)$. Induction pins the full chain, even for a general entangled trial vector. The unique internal ground vector is the resulting product. The affine update is an instance of rank-one quantum 2-SAT transfer. [De Beaudrap and Gharibian, §2.2](https://doi.org/10.4230/LIPIcs.CCC.2016.27)

For $h_*=|01\rangle\langle01|$, the sine of the angle of the two lines gives $\|h_c-h_*\|\le s=\sqrt2/16$. Consecutive base projections have zero product, so neighboring bond projections have product norm at most $2s$. The endpoint pin and its first bond have product norm at most $s$. For projections $E,F$, Cauchy–Schwarz on their ranges gives $EF+FE\ge-\|EF\|(E+F)$. In the square of the chain Hamiltonian $K$, nonadjacent terms commute and contribute positively. A term has at most two neighbors, so $K^2\ge d K$ for $d=1-4s>1/2$.

Join the two final qubits with the projection $Q$ onto their antisymmetric line. The uncoupled pair $K_0$ has its unique product ground line $v$ and gap $d$. The expectation of $Q$ on $v$ is
$$
e=\frac{(z-z')^2}{2(1+z^2)(1+z'^2)}.
$$
In fact $K_0+Q\ge(e/6)I$. Write $w=t v+y$ with $y\perp v$. Then $e|t|^2\le2\|Qw\|^2+2\|y\|^2$ and $e\le1$, giving the estimate using $d>1/2$. If $z=z'$, adding $Q$ preserves the unique ground line and the gap is at least $d$.

## Codes and nearest-neighbor layout

Choose depths, block lengths, and message lengths by
$$
x_1=1,\quad n_j=2^{8x_j+8},\quad k_j=n_j/4,\quad x_{j+1}=x_j+k_j+4.
$$
Take $b=4n_L$. Every $n_j$ divides $b$. Choose an $n_j\times k_j$ binary matrix $G_j$ sending each nonzero message to a word of weight at least $n_j/8$. A random matrix fails with probability at most $2^{k_j-n_j[1-h_2(1/8)]}<1$, by the binary Hamming-ball bound and a union bound over nonzero inputs.

At layer $j$, divide the rows into blocks of $n_j$. Each block in each half has an independent $k_j$-bit input. Its encoded row letters $c_{j,i}$ are the entries of its codeword. Thus each layer stores $b/4$ bits. Both halves use the same matrices and row partitions.

Number columns by $u=0,\dots,b/2-1$ from the cut in each half. A site has one quantum qubit and two classical bits $s,v$. In slab $[x_j,x_j+k_j]$, column $u=x_j+t$, $1\le t\le k_j$, stores bit $t$ in $v$ by enforcing vertical equality inside each block. For row $i$ with within-block index $i'$, pin $s_{x_j+k_j,i}=0$ and impose the horizontal checks
$$
s_{u-1,i}=s_{u,i}\mathbin{\oplus}(G_j)_{i',t}v_{u,i}.
$$
These are diagonal two-site projectors onto forbidden assignments. They give $s_{x_j,i}=c_{j,i}$. Pin unused registers to zero. Each input label has precisely one valid completion. The slabs are disjoint and fit in the half-width. The quantum bond from $u+1$ to $u$ uses $h_0$ except at $u=x_j$, where the endpoint register $s_{u,i}$ controls the choice of $h_c$. The final parameter in row $i$ is exactly
$$
z_i=a\sum_{j=1}^L c_{j,i}r^{x_j}.
$$
There is a bounded number of unit-norm terms per site. Vertical equality on otherwise pinned $s$ bits in one seam column can connect the interaction graph without affecting the proof.

## The full spectrum and mutual information

The Hamiltonian preserves every complete classical assignment. An invalid assignment has energy at least one. For two equal valid labels, each independent row pair has a unique product zero vector and a gap of at least $d$. For unequal labels let $j$ be their first unequal layer. At least $n_j/8$ rows in one block differ at that layer and agree at all earlier layers. The geometric tail gives $|z_i-z'_i|\ge (a/2) r^{x_j}$ on those rows. Since $0\le z_i,z'_i<1$, their comparison expectations satisfy $e\ge(a^2/32)r^{2x_j}$. The lower bound on each whole row Hamiltonian can be summed throughout the classical sector, including on entangled quantum inputs. As $n_jr^{2x_j}=256$, the sector has energy at least $a^2/6=1/1536$. This proves the absolute global gap and exhausts all zero vectors.

The $N=2^{Lb/4}$ matched labels give vectors $|a_m\rangle|b_m\rangle$ that are orthonormal on each side because the classical registers retain all messages. The normalized projector and both its marginals have $N$ equal nonzero eigenvalues. All three entropies are $\log_2 N$. The ordinary mutual information is therefore $\log_2 N$ across $b$ geometric bonds.

For normalized purified-distance smoothing, fixed-marginal max-information is exactly $\max(0,\log_2[N(1-\varepsilon^2)])$. Local label readout of a dominated smoothed state gives $p_{xy}\le a_xy_y$ with $\sum a_x=1$ and $\sum y_y=\operatorname{Tr}Y$. Fidelity with the uniform equal-label distribution and Cauchy–Schwarz give $\sqrt{1-\varepsilon^2}\le N^{-1/2}\sum_x\sqrt{p_{xx}}\le\sqrt{\operatorname{Tr}Y/N}$. For attainment, distribute $p=\max(1/N,1-\varepsilon^2)$ uniformly on equal pairs and $1-p$ uniformly on unequal pairs. Both marginals are preserved.

For an AGSP with operator Schmidt rank $D$ and squared norm shrinkage $\Delta$, the table $M_{ij}=\langle a_i b_j|K|a_i b_j\rangle$ has rank at most $D$, diagonal entries one and off-diagonal entries of modulus at most $\sqrt\Delta$. The trace–Frobenius bound gives $N\le D[1+(N-1)\Delta]$. If $D<N$, it follows that $D^2\Delta\ge D(N-D)/(N-1)\ge1$. Good AGSPs for this family require at least the rank of its exact ground projector. The two-dimensional corollary of Arad, Firanko and Jain assumes a local gap and gives a near-linear estimate for a vertical cut. [arXiv:2310.19028v2, §2 and §5.4](https://arxiv.org/html/2310.19028v2)

## Boundary algebra and shells

In either half, compression to the internal ground space makes each one-qubit seam observable diagonal in the label basis. The Pauli $X$ on row $i$ has entry $2z_i/(1+z_i^2)$, an injective function on this range. These coordinates separate every pair of labels. Polynomial interpolation on the finite set of labels shows that they generate all of $\mathbb C^N$. Its logarithmic dimension equals the mutual information in this example.

For a shell estimate, let $C_j$ consist of columns through $x_j+k_j$ in the right half and put $C_0=\varnothing$. Conditional on the whole label, the state on $C_j$ is pure, so $I(A:C_j)=S(C_j)$. The orthogonal classical registers in $C_j$ retain $jb/4$ bits. Conditional on them, the remaining dependence in its qubit at depth $u$ changes its spinor parameter by at most $ar^{x_{j+1}-u}/(1-r)$ compared to setting deeper bits to zero. Measuring in that reference spinor basis has failure probability at most $r^{2(x_{j+1}-u)}$. Dephasing and $h_2(t)\le 3\sqrt{t}$ bound the conditional one-site entropy by $3r^{x_{j+1}-u}$. Summing over the slab gives at most $3br^4/(1-r)<b/1000$ by subadditivity. Thus every successive shell contributes at least $(1/4-1/1000)b$ bits by the chain rule.

There is an exact boundary-patch calculation for complete right half-rows. If $R$ is a set of rows, their registers hold the $k_j$ bits of every layer-$j$ block meeting $R$. These bits determine all their spins. Thus $I(A:B_R)$ is the sum of $k_j$ over all such blocks and layers. In top-to-bottom order row $i$ contributes $\sum_{j:\,n_j\mid(i-1)}k_j$ bits conditioned on the preceding rows. The first row contributes at least $b/16$ bits and meets one seam bond.

The small regional gap can also be seen directly. In a single complete row all vertical checks disappear. Choose the row and one input bit so that the last generator has a nonzero entry there. A legal classical program with just this last output bit differing has no zero vector, and the internal quantum ground vector has comparison energy at most $a^2r^{2x_L}/2=2/b$. The row has zero vectors in matched sectors. Its spectral gap is at most $2/b$.

The [rank-two recovery example](https://github.com/LionSR/TNLean/pull/11092) has an area law and obstructs fixed-width global recovery. The [G-injective PEPS-span bound](https://github.com/LionSR/TNLean/pull/11093) includes a degeneracy term on arbitrary cuts. Here the entire violation is the entropy of the common label.
