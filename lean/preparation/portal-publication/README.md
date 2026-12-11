# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mane’s upper bound on root moduli of negative-index generalized Fibonacci polynomials

## Original statement

    For every integer $k\ge 3$ and every integer $n<0$, let $\zeta_{n,k}$ be the maximum of $|z|^k$ over the nonzero complex roots $z$ of $F_{n,k}$. Set $\zeta_{n,k}=0$ if there are no nonzero roots or if $F_{n,k}$ is identically zero. Prove or disprove Mane’s upper bound
    $$
    \zeta_{n,k}\le \left\lfloor\frac{|n|}{k}\right\rfloor .
    $$

## Source or original work

    S. R. Mane, Identically vanishing k-generalized Fibonacci polynomials, arXiv preprint, version four, February 2026. Section Six, Conjecture Six dot Six, first sentence, on printed page twenty.

## Definitions and assumptions

    For an integer $k\ge 3$, let $(F_{m,k})_{m\in\mathbb Z}$ be the family of polynomials in $\mathbb Z[x]$ with $F_{1,k}=1$ and $F_{m,k}=0$ for $-(k-2)\le m\le 0$. The recurrence is
    $$
    F_{m,k}(x)=\sum_{j=1}^{k}x^{k-j}F_{m-j,k}(x).
    $$
    For smaller indices it is solved backwards as
    $$
    F_{m,k}(x)=F_{m+k,k}(x)-\sum_{j=1}^{k-1}x^jF_{m+j,k}(x).
    $$
