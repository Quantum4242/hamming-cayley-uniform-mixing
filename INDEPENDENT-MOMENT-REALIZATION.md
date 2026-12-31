# A second proof of ordinary involution moment realization

Private analytic refinement, 2026-12-31. This is an independent existence proof for the moment-image statement in Appendix A of the structural Cayley manuscript. It avoids counting the full family of subsets. It uses a quadratic Boolean perturbation of a prescribed binary Gram realization, followed by a constructive dimension induction. The previously archived exact count formula is a separate stronger statement, not re-proved here. The dimension-five base and the full ordinary subset existence theorem are now end-to-end Lean certified by this independent route. The stronger exact count formula remains analytic.

## Precise statement

Write $V_d=\mathbb F_2^d$. For an ordinary subset $S\subset V_d\setminus\{0\}$, define
$$
 L_i(S)=\sum_{x\in S}[x_i]\pmod 4,\qquad
 B_{ij}(S)=\sum_{x\in S}x_ix_j\pmod2\quad(i<j),
$$
where brackets mean integer bits. Then for every $d\ge5$ and every target $L\in\mathbb Z_4^d$, $B\in\mathbb F_2^{\binom d2}$, there is a zero-free ordinary subset realizing these moments. No multiset or signed connection set is used.

The binary symmetric matrix $M$ with diagonal $L_i\bmod 2$ and off-diagonal $B_{ij}$ is prescribed by the target. Equivalently, any realizing set satisfies $M=\sum_{x\in S}xx^\top$ over $\mathbb F_2$.

## 1. Base in dimension five: rank at least two

An initial ordinary subset $S_0\subset V_5\setminus\{0\}$ realizes the binary matrix $M$: include $e_i+e_j$ for each desired $B_{ij}=1$, then independently include $e_i$ when necessary to correct the diagonal. These labels are distinct. Only the remaining five high bits of the first moments need to be corrected.

Let $Q$ be the 16-dimensional binary vector space of multilinear Boolean polynomials $q(x)$ of degree at most two in five variables (constant, five linear, ten quadratic coefficients). Write $T_q=\{x\ne0:q(x)=1\}$, and set $S(q)=S_0\triangle T_q$, symmetric difference. Every $T_q$ has binary moment matrix zero: summing $x_ix_jq(x)$ over the full Boolean cube gives zero modulo two, because its multilinear reduction has degree at most four. Indeed the sum of any monomial missing at least one of five variables is even. Excluding $x=0$ changes none of these coordinate-weighted sums. Thus $S(q)$ always realizes $M$.

Define the high-bit correction $F:Q\to V_5$ by
$$
 F_i(q)=\frac{1}{2}\left(L_i(S(q))-L_i(S_0)\right)\pmod 2,
$$
where each difference is taken first as an integer count (necessarily even), then divided by two and reduced modulo two. Equivalently,
$$
 F_i(q)=\frac12\sum_{x\in V_5}[x_iq(x)]-
  \sum_{x\in S_0}x_iq(x)\pmod2.
$$
This expression is well-defined since the first sum has even parity. In particular $F(0)=0$.

For each $a\in V_5$, put $g_a(q)=a\cdot F(q)$. The exact polarization over $\mathbb F_2$ is
$$
 g_a(q+r)+g_a(q)+g_a(r)
 =D_a(q,r):=\sum_{x\in V_5}(a\cdot x)q(x)r(x).
\tag{1}
$$
For the first summand in $F_i$, this follows from the integer identity $[q+r]=[q]+[r]-2[qr]$; the second summand is binary-linear in $q$. Thus $g_a$ is a Boolean quadratic function on the coefficient space, and $D_a$ is its alternating bilinear form.

**Uniform bias bound.** If $a\ne0$, an invertible linear coordinate change on $V_5$ takes $a\cdot x$ to the first coordinate. Substitution and multilinear reduction preserve the entire space $Q$ and are invertible. The right side of (1) is then the sum of $x_1 q(x)r(x)$ over the Boolean cube, i.e. the coefficient of $x_1x_2x_3x_4x_5$ after multilinear reduction. Such a coefficient can only arise from products of complementary degree-two monomials in $x_2,x_3,x_4,x_5$. The six such monomials pair into three complementary pairs, with a nonsingular two-by-two off-diagonal block for each pair. All other monomials give zero. Hence $D_a$ has rank exactly six and its radical occupies $2^{-6}$ of $Q$.

For uniform $q\in Q$, put $b_a=\mathbb E(-1)^{g_a(q)}$. Changing variables in the square of this real expectation gives
$$
 b_a^2=\mathbb E_{h\in Q}(-1)^{g_a(h)}
 \mathbb E_{q\in Q}(-1)^{D_a(h,q)}.
$$
The inner expectation is one for $h\in\operatorname{rad}D_a$ and zero otherwise by binary character orthogonality. Consequently $\lvert b_a\rvert\le 1/8$ for all $a\ne0$.

**Extra vanishing from the initial Gram matrix.** For a linear polynomial $\ell_p(x)=p\cdot x$, the integer count $\sum_x[x_i\ell_p(x)]$ equals 0 if $p=0$, 16 if $p=e_i$, and 8 otherwise. In all cases it is divisible by four. Therefore
$$
 F(\ell_p)=Mp.
$$
Moreover $D_a(q,\ell_p)=0$ for all $q$ (degree at most four). Translation by $\ell_p$ multiplies the character $(-1)^{g_a(q)}$ by $(-1)^{a^\top Mp}$. If $a\notin\ker M$, choose $p$ with $a^\top Mp=1$, using symmetry of $M$. Thus $b_a=0$ unless $a\in\ker M$.

When $\operatorname{rank}M\ge2$, the kernel has dimension at most three. For any desired $w\in V_5$, binary Fourier inversion of the indicator $F(q)=w$ now yields
$$
 \Pr(F(q)=w)
 =2^{-5}\left(1+\sum_{a\ne0}(-1)^{a\cdot w}b_a\right)
 \ge 2^{-5}(1-7/8)>0.
$$
The desired correction is therefore attained by at least one Boolean polynomial, hence by the ordinary subset $S(q)$. This is an existence proof for every target of Gram rank at least two; the finite average serves as a proof by character orthogonality, not a subset search.

## 2. Base in dimension five: rank zero or one

Let $q_*(x)=x_2x_3+x_4x_5$ over $\mathbb F_2$, and let $T_*$ be its support. It has binary moment matrix zero by the same degree argument. Restricting to $x_1=1$ gives six satisfying points (exactly one of the two products is one). Restricting to any one of $x_2,x_3,x_4,x_5=1$ gives eight satisfying points, since varying the paired variable flips the polynomial and $x_1$ remains free. Thus $L(T_*)=2e_1\pmod4$. The support excludes zero and all coordinate basis vectors.

For invertible $T\in\operatorname{GL}(5,2)$, the image of a zero-free subset under $T$ remains zero-free and has binary moment matrix $TMT^\top$. When $M=0$, the modulo-four XOR identity gives
$$
 L_i(TS)
 =\sum_j [T_{ij}]L_j(S)-2\sum_{j<k}[T_{ij}T_{ik}]B_{jk}(S)
 =\sum_j[T_{ij}]L_j(S)\pmod4.
$$
The last equality uses the vanishing of *every* binary pair moment; there is no assertion of ordinary integral linearity for general first moments. In particular $L(T(T_*))=2Te_1$ in the natural binary-to-even-coordinate identification. 

If $M=0$, the target is $L=2w$, and the empty set realizes $w=0$. Otherwise choose an invertible $T$ with $Te_1=w$, and use the image of $T_*$.

If $\operatorname{rank}M=1$, symmetry over $\mathbb F_2$ implies $M=uu^\top$ for a nonzero $u$: write the rank-one matrix as $u c^\top$, choose an index with $u_i=1$, and symmetry forces $c=c_i u=u$ because $c\ne0$. The singleton ${u}$ has that binary matrix. The residual first target is even, $L-[u]=2w$. For $w=0$ the singleton suffices. For nonzero $w=u$, choose $Te_1=w$; for $w\ne u$, the two vectors are independent, so extend $Te_1=w,Te_2=u$ to an invertible map. In either case the image $T(T_*)$ excludes $u$, since its preimage is $e_1$ or $e_2$. The disjoint union ${u}\cup T(T_*)$ realizes the desired syndrome. This covers all remaining ranks, with no classification of quadratic refinements needed.

## 3. Constructive dimension induction

For $d\ge4$, every $k\in\mathbb Z_4$ and $y\in V_d$ is realized as $(|J|\bmod4,\sum_{x\in J}x)$ by an ordinary subset $J\subset V_d$ (zero is allowed in this auxiliary subset), with at most six elements. Explicitly choose independent auxiliary vectors where needed:

- $k=0,y=0$: empty; $k=0,y\ne0$: $\{0,u,v,y+u+v\}$, with $y,u,v$ independent.
- $k=1$: $\{y\}$.
- $k=2,y\ne0$: $\{0,y\}$; $k=2,y=0$: the union of disjoint triangles $\{u,v,u+v\}$, $\{w,z,w+z\}$ given by four independent vectors.
- $k=3$: any triangle translated by $y$. Its size is odd, so its vector sum is $y$.

Assume full ordinary moment realization in dimension $d$. In $V_{d+1}=V_d\times\mathbb F_2$, pick $J\subset V_d$ with cardinality residue $k=L_{d+1}$ and xor $y_i=B_{i,d+1}$. Embed it in the last-bit-one fibre, where every label is nonzero even if $0\in J$. Its contribution to all moments involving the new coordinate exactly matches the target. Subtract its first and second moments in the old coordinates and realize the residual syndrome by $I\subset V_d\setminus\{0\}$ in the last-bit-zero fibre. The two fibres are disjoint, so their union realizes the full target as an ordinary zero-free subset. Applying the base in dimension five proves surjectivity for every $d\ge5$.

The dimension induction does not claim a polynomial-time construction for the base, nor the stronger exact counting formula. It replaces the entire higher-dimensional counting argument by a small-subset constructive step.

## 4. Formal status and relation to inverse design

Thirteen new modules (1935 source lines, 48 explicit standard-only axiom audits) are compiled and independently replayed with stock LeanChecker:

- [InvolutionMomentXor.lean](formal/InvolutionMomentXor.lean): symbolic arbitrary-dimensional modulo-four XOR and first/second moment phase compression.
- [InvolutionMomentLift.lean](formal/InvolutionMomentLift.lean): cardinality/xor subset realization.
- [InvolutionMomentExtension.lean](formal/InvolutionMomentExtension.lean): zero-free dimension extension and inverse-design bridge, initially with an explicit dimension-five base hypothesis.
- [InvolutionMomentQuadratic.lean](formal/InvolutionMomentQuadratic.lean): symbolic degree-two Gram preservation, modulo-four perturbation and binary high-bit polarization.
- [InvolutionMomentSupport.lean](formal/InvolutionMomentSupport.lean): actual zero-free ordinary support conversion and explicit 32-word quadratic witness.
- [InvolutionMomentTransport.lean](formal/InvolutionMomentTransport.lean): exact first/second moment transport under an injective binary row map; zero-Gram transport of the witness.
- [InvolutionMomentRankZero.lean](formal/InvolutionMomentRankZero.lean): explicit invertible coordinate transform; every rank-zero dimension-five target with arbitrary even first moments is formally realized.
- [InvolutionMomentRankOne.lean](formal/InvolutionMomentRankOne.lean): two compatible invertible coordinate moves, preservation of zero-free support, avoidance of a prescribed nonzero vector, and every rank-one dimension-five target with compatible first moments.
- [InvolutionMomentBias.lean](formal/InvolutionMomentBias.lean): abstract Fourier-surjectivity criterion and quadratic bias bound.
- [InvolutionMomentCoeff.lean](formal/InvolutionMomentCoeff.lean): actual quadratic polynomial coefficient-space correction, polar character, and Gram-column linear shifts.
- [InvolutionMomentRankSix.lean](formal/InvolutionMomentRankSix.lean): direct six-dimensional symplectic witness in every nonzero frequency, giving a radical-cardinality bound.
- [InvolutionMomentHighBias.lean](formal/InvolutionMomentHighBias.lean): bias vanishing from Gram columns; at most seven nonzero characters in their annihilator; high-rank correction surjectivity.
- [InvolutionMomentComplete.lean](formal/InvolutionMomentComplete.lean): synthesis of arbitrary symmetric binary Gram matrices, complete rank split, high-rank five-dimensional ordinary subset realization, and the following unconditional endpoints:
  - `NaturalClock.Moment.allMoments_five`
  - `NaturalClock.Moment.allMoments_ge_five`
  - `NaturalClock.Moment.inverse_design_ge_five`

The Lean proof of the higher-rank base uses a redundant coefficient space indexed by all subsets of the five coordinate labels, with degree greater than two ignored. This convenient representation does not enumerate its elements. Rather than using a general coordinate change to calculate the full polar rank, it directly chooses one coordinate on which a frequency is one and the six complementary quadratic monomials on the other four coordinates. The three symplectic pairs give an injection of a six-bit space times the radical into the full coefficient space, proving the needed radical ratio at most 1/64. Only small fixed coordinate-set identities (900 identities among five coordinate labels), 32-word arithmetic counts, and symbolic five-by-five identities enter kernel computation; there is no enumeration of involution subsets or candidate graphs.

The ordinary zero-free subset existence theorem and phase-linear inverse-design equivalence are now fully certified, not conditional on the previously explicit base. The stronger exact enumeration/counting formula remains analytic; it is not claimed Lean certified. The inverse-design endpoint concerns the phase constraints in the moment reduction, not by itself the independent physical rank-one cover and clock-locking hypotheses.

Thus the theorem in this note is an additional independent analytic proof of the original **existence** result. The original Fourier counting formula, whose proof works in all dimensions directly, remains a separately recorded stronger analytic result. All prior references on Boolean quadratic Gauss/Walsh sums still apply; neither proof claims novelty of the classical bias argument itself.
