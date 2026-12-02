# Degenerate ground projectors and the width of a recovery buffer

## A sufficient condition for an area law

Let \(P\) be a nonzero ground-space projector, and let \(\rho=P/\operatorname{Tr}P\). The state under consideration is the normalized projector, not a chosen pure vector in its image. For a cut \(A:B\), define fixed-marginal max-information (in bits) by
\[
I_{\max}(A:B)_\rho=\log_2\inf\{\operatorname{Tr}Y_B:\ Y_B\ge 0,\ \rho_{AB}\le \rho_A\otimes Y_B\}.
\]
Suppose \(B=C\sqcup D\), and a channel \(\mathcal R:C\to CD\) recovers \(\rho\) from \(\rho_{AC}\). For \(d_C=\dim\mathcal H_C\), the general bound \(\rho_{AC}\le d_C \rho_A\otimes I_C\) follows by twirling on \(C\) over \(d_C^2\) orthogonal Weyl unitaries including the identity. Applying the channel gives a feasible \(Y_B=d_C\mathcal R(I_C)\) of trace \(d_C^2\). Thus
\[
I_{\max}(A:B)_\rho\le 2\log_2 d_C.
\]
Ordinary mutual information obeys the same bound by data processing. These bounds are linear in the boundary size for bounded local dimension and a constant-width collar on a fixed-dimensional grid.

This applies if \(P\) has any bounded-range commuting projector parent on the same registers. If no parent term meets both \(A\) and \(D\), write \(P=EF\), where \(E,F\) are the commuting products of local kernel projectors on \(AC\) and \(CD\), respectively. With \(R=\operatorname{Tr}_D F\), the recovery map on the support of \(R\) is
\[
X\longmapsto F\big[(R^{-1/2}XR^{-1/2})\otimes I_D\big]F.
\]
It is completely positive, and its output trace is \(\operatorname{Tr}(\Pi_R X)\), with \(\Pi_R\) the support projector. Extend the map to a channel by adding \(\operatorname{Tr}((I-\Pi_R)X)\) times any fixed normalized state. Positivity of \(F\) implies \(\operatorname{supp}F\subseteq\operatorname{supp}R\otimes\mathcal H_D\). Partial trace of \([E,F]=0\) gives \([E,I_A\otimes R]=0\). Substituting \(\rho_{AC}=E(I_A\otimes R)/\operatorname{Tr}P\) gives \(EF/\operatorname{Tr}P\) exactly, including for singular marginals.

## An open-box benchmark with a uniform gap

Take \(b\) parallel open spin-1 AKLT chains of bulk length \(N\ge3\), capped at both ends by physical qubits. Embed the chains as rows of a square or cubic box. Let \(A,D\) be the opposite cap faces and let \(C\) contain all \(N\) bulk layers. Here \(b\) is the size of one transverse face. To make the normalized full ground projector have rank exactly two, put an extra bit at each site and add nearest-neighbor ferromagnetic equality projectors on the connected box. The two constant bit strings are the only zero-energy configurations. The chain Hamiltonians and the bit Hamiltonian act on disjoint factors, so the gap of their sum is the minimum of the individual gaps.

### State and boundary-gap check

Use the Cartesian AKLT tensors \(A_i=\sigma_i/\sqrt 3\) for the three Pauli matrices. Their transfer channel is \(\mathcal E(X)=\operatorname{Tr}(X)I/2-(X-\operatorname{Tr}(X)I/2)/3\). The open map \(V_n\) from two virtual qubits has matrix elements \((A_{i_1}\cdots A_{i_n})_{ab}\), with \(a,b\) inputs and the word as output. In this convention the Gram matrix is, up to complex conjugation and ordering of factors, the unnormalized Choi matrix of \(\mathcal E^n\). Its eigenvalues are \((1+3(-1/3)^n)/2\) and \((1-(-1/3)^n)/2\) with multiplicities one and three. They lie in \([4/9,2/3]\) for \(n\ge2\).

For the capped row, use the standard open-chain AKLT bulk parent, with kernel \(\operatorname{ran}V_N\) and uniform open-chain gap \(\gamma>0\). See the [original AKLT paper](https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-115/issue-3/Valence-bond-ground-states-in-isotropic-quantum-antiferromagnets/cmp/1104161001.pdf) and the [boundary-spin construction](https://arxiv.org/abs/0802.3221). The left boundary term projects onto the complement of the range of the one-site edge isometry \(Wr=(A_ir)_i\), with the cap forming the row index of each \(A_i\). The right term uses transposed tensors. Each is a two-site projector.

For the left term, a vector of cap and left virtual coordinates is a \(2\times2\) matrix \(M\), with all remaining virtual or cap indices treated as spectators. The vector before contracting the rest of the chain is \(X=(MA_i)_i\). We have \(\|X\|_F=\|M\|_F\) and \(W^\dagger X=\mathcal E(M)\), so the squared norm removed by \(WW^\dagger\) is
\[
\|(I-WW^\dagger)X\|_F^2
  =\tfrac89\|M-\tfrac12\operatorname{Tr}(M)I\|_F^2.
\]
On contracting the remaining \(N-1\) bulk sites this lower bound loses at most the factor \(4/9\) from the smallest Gram eigenvalue. The right edge has the same bound. The two resulting virtual Bell-line projections commute because their pairs are disjoint. The sum of their complementary projections is at least the projection off their joint line. Finally, \(\|V_N\|^2\le2/3\), so the cap sum \(Q\), compressed to the physical bulk kernel, costs at least \(\delta=16/27\) times squared physical distance to the joint capped line. This line is in the kernel of all terms and is the entire joint kernel.

For a vector \(v=x+y\) perpendicular to the joint line, decompose \(x\) in the bulk kernel and \(y\) perpendicular to it. Then
\[
\delta\|x\|^2\le 2\langle v,Qv\rangle+4\|y\|^2,\qquad
\gamma\|y\|^2\le\langle v,H_{\mathrm{bulk}}v\rangle .
\]
The first inequality uses \(\|Q\|\le2\) and the triangle inequality for \(Q^{1/2}\). The total gap is therefore at least \(\min\{\delta/2,\gamma/(1+4/\delta)\}>0\), independent of \(N\) and \(b\).

### Optimal recovery, including joint channels

The normalized capped row has amplitudes \((A_{i_1}\cdots A_{i_N})_{ab}/\sqrt2\). Its cap state is the normalized Choi state of \(\mathcal E^N\), up to a change in ordering. Write \(t=(-1/3)^N\). The cap density has spectrum \((1+3t)/4,(1-t)/4,(1-t)/4,(1-t)/4\), and each cap is maximally mixed. This also follows from the [two-end reduced state of Fan, Korepin, and Roychowdhury](https://arxiv.org/abs/quant-ph/0406067).

Define \(F\) to be root fidelity. [Pure-state recovery duality](https://arxiv.org/abs/1410.1441) identifies the optimum root fidelity for recovering the row from \(AC\) with \(\max_{\sigma_D}F(\rho_{AD},\rho_A\otimes\sigma_D)\). Joint conjugate spin rotations on \(A,D\) preserve the cap state. Haar averaging and concavity in \(\sigma_D\) make \(I_D/2\) optimal. The optimum squared fidelity is
\[
 g_N=\left(\frac{\sqrt{1+3t}+3\sqrt{1-t}}{4}\right)^2
    =1-\tfrac34\,9^{-N}+O(27^{-N}).
\]
The product-row optimum is \(g_N^b\) even for an arbitrary joint recovery channel, by independent spin twirls in the pure-state dual problem (or [multiplicativity of fidelity of recovery](https://arxiv.org/abs/1502.07973)). The bit layer does not change this optimum. Reading one bit in \(C\) and writing its value to \(D\) recovers the classical factor exactly. Conversely, discarding the bit outputs of any joint recovery and using the independent bit marginal on \(C\) as ancillary input gives a valid row-only channel whose fidelity cannot be worse.

Thus the optimum purified error is \(\sqrt{1-g_N^b}\). At any fixed error target \(0<\epsilon<1\), the minimal thickness is \(\log_9 b+O_\epsilon(1)\). More precisely, if \(b\,9^{-N}\to a\) in a sequence with \(N\to\infty\), the error tends to \(\sqrt{1-\exp(-3a/4)}\). A constant-width collar cannot give constant global error bounded away from one in this family, even though the gap is uniform and the interactions have bounded degree and range. This also rules out a uniformly bounded-range commuting projector parent with exactly the same ground space.

### Implication for the mixed-state area law

The example has an area law, even at zero smoothing: \(I_{\max}(A:CD)=2b+1\) with the bit layer. For the pure chain product, the \(A\)-marginal is maximally mixed on a \(2^b\)-dimensional space, so the state is maximally entangled on its two Schmidt supports and the fixed-marginal maximum information is \(2b\). Dephasing the classical bit on the \(CD\) side in the trace minimization makes its two orthogonal sectors independent; each sector contributes the same minimum trace, adding one bit. In particular, the logarithmic overhead arises from counting every site of the collar, not from large actual max-information. A recovery approach to the general mixed-state area law must distinguish global recovery accuracy from the information-carrying dimension of the collar. An ordinary mutual-information approach may instead use \(I(A:CD)=I(A:C)+I(A:D\mid C)\) directly with an area-scaled conditional bound. Neither reduction proves the general ground-projector area law from the global gap alone.

## Lean formalization

The algebraic, channel-theoretic, and recovery-bound results above are formalized in `TNLean/MPS/Examples/AKLT/AKLTOpenRecovery.lean` (namespace `MPSTensor`):

- **Fixed-marginal max-information and recovery area law:** `fixedMarginalMaxInfo`, `marginalAC`, `posSemidef_le_card_smul_partialTraceRight_kronecker_one` (Weyl-twirl domination $\rho_{AC} \le d_C \rho_A \otimes I_C$), and `fixedMarginalMaxInfo_le_two_mul_logb_of_recovery` ($I_{\max}(A:CD)_\rho \le 2 \log_2 d_C$).
- **Commuting-projector Petz-type recovery channel:** `liftAC`, `liftCD`, `projectorPetzRecovery`, `projectorPetzRecovery_apply_of_idem`, `projectorPetzRecovery_isKrausCPTP` (including singular $R = \operatorname{Tr}_D F$), `idTensorMap_projectorPetzRecovery_marginalAC`, and `commutingProjector_fixedMarginalMaxInfo_le` ($I_{\max}(A:CD)_{P/\operatorname{Tr} P} \le 2 \log_2 d_C$).
- **Open AKLT transfer channel, cap compression, and boundary cap density:** `akltCartesianNormalized`, `akltCartesianNormalized_transferMap_eq`, `akltCartesianNormalized_transferMap_pow`, `akltCapEdgeIsometry`, `akltCapPreVector`, `akltCap_compression_quadratic_form` ($\|(I - W W^\dagger) X\|_F^2 = \frac{8}{9}\|M - \frac{1}{2}\operatorname{Tr}(M) I\|_F^2$), `pureMarginalAD`, `akltCappedRowState`, `akltBellProj`, `akltCapDensity`, `akltCapDensity_eq_bell_decomp`, `akltBellUnitary`, `akltCapDensity_bell_spectrum`, and `akltCapDensity_marginals`.
- **Optimal recovery fidelity and $b$-row collar-width lower bound:** `akltOptimalSquaredFidelity` ($g_N$), `akltParallelRowsState`, `akltParallelRows_cap_rootFidelity_sq_eq` (attainment $F(\rho_{AD}^{\otimes b}, \rho_A \otimes (I/2)^{\otimes b})^2 = g_N^b$), `akltParallelRows_recovery_sq_fidelity_le` (upper bound $F^2 \le g_N^b$ for arbitrary joint CPTP channels), `akltOptimalSquaredFidelity_defect_bounds` (exact rationalized defect and $g_N \le 1 - \frac{27}{40} 9^{-N}$), and `akltParallelRows_collar_width_lower_bound` ($N \ge \log_9 b - \log_9\bigl(\frac{40}{27}\log\frac{1}{1-\varepsilon^2}\bigr)$).

The bulk-plus-cap spectral gap combination, the classical bit-layer factor, and the asymptotic limit $b\,9^{-N} \to a$ remain paper arguments in this note. The finite cap spectra and cap quadratic form can also be checked independently using the Python standard library: run `python3 scripts/check_aklt_open_recovery.py`.
