# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bluhm et al.’s Conjecture 6.6 on the minimum compatibility degree of a binary measurement paired with a finite measurement

## Original statement

    Let $s_{\mathbb{C}}(E,F)$ be the largest $s\in[0,1]$ for which the noisy pair is compatible. Let $s_{\mathbb{C}}(d,2,(2,k+1))$ be the minimum of this degree over all pairs of the specified sizes.
    
    Does the following equality hold for every $d\ge 2$ and $k\ge 1$, with the minimum attained by the pair below?
    
    $$
    s_{\mathbb{C}}(d,2,(2,k+1))=c_k,\qquad
    c_k=\frac{k-1+\sqrt{k+1}}{2k}
    =\frac12\left(1+\frac{1}{1+\sqrt{k+1}}\right)
    $$
    
    On the first two coordinates use the Hadamard projections and the computational-basis projections in the following order.
    
    $$
    E^{(2)}=\left(
    \frac12\begin{pmatrix}1&1\\1&1\end{pmatrix},
    \frac12\begin{pmatrix}1&-1\\-1&1\end{pmatrix}
    \right),
    $$
    
    $$
    F^{(2)}=\left(
    \begin{pmatrix}0&0\\0&1\end{pmatrix},
    \begin{pmatrix}1&0\\0&0\end{pmatrix},
    \underbrace{0_2,\ldots,0_2}_{k-1\text{ zero effects}}
    \right).
    $$
    
    Extend both measurements by uniform effects on the orthogonal complement, where $I_0$ denotes the empty block. This gives the candidate minimizing pair on $\mathbb C^d$.
    
    $$
    E_a=E_a^{(2)}\oplus\frac{I_{d-2}}{2},\qquad
    F_b=F_b^{(2)}\oplus\frac{I_{d-2}}{k+1}.
    $$

## Source or original work

    Andreas Bluhm, Eric Evert, Igor Klep, Victor Magron, and Ion Nechita. Inclusion constants for free spectrahedra with applications to quantum incompatibility. arXiv:2512.17706v1 (2025). DOI 10.48550/arXiv.2512.17706. §6.2, p. 43, Conjecture 6.6. See Eq. (7) on p. 5 for the dimension range and §7.3 on p. 51 for the qubit subcase.

## Definitions and assumptions

    Fix integers $d\ge 2$ and $k\ge 1$. Let $E=(E_1,E_2)$ and $F=(F_1,\ldots,F_{k+1})$ be positive operator-valued measures (POVMs) on $\mathbb{C}^d$. Their effects are positive semidefinite complex matrices with $\sum_a E_a=I_d$ and $\sum_b F_b=I_d$. Zero effects are allowed.
    
    For $s\in[0,1]$, add uniform white noise using the same parameter for both measurements.
    
    $$
    E_a(s)=sE_a+(1-s)\frac{I_d}{2},\qquad
    F_b(s)=sF_b+(1-s)\frac{I_d}{k+1}.
    $$
    
    The noisy pair is compatible if there is a joint POVM $(J_{a,b})_{1\le a\le 2,\ 1\le b\le k+1}$ on $\mathbb{C}^d$ with the two marginals below. Each $J_{a,b}$ is positive semidefinite and $\sum_{a,b}J_{a,b}=I_d$.
    
    $$
    E_a(s)=\sum_{b=1}^{k+1}J_{a,b}\quad (a=1,2),\qquad
    F_b(s)=\sum_{a=1}^2 J_{a,b}\quad (b=1,\ldots,k+1).
    $$
