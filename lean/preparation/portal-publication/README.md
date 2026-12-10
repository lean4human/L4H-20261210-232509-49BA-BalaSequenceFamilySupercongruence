# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bala’s supercongruence conjecture for the sequence family in OEIS A351858

## Original statement

    For each positive integer $k$, expand the following quotient as a formal power series at zero and define $u_k$ by
    $$G_k(x)=\frac{(1+x+\cdots+x^k)^{k+1}}{(1+x+\cdots+x^{k-1})^k},\qquad u_k(n)=[x^n]G_k(x)^n.$$
    
    Peter Bala conjectured that for every integer $k\ge 2$, every prime $p\ge 5$, and all positive integers $n$ and $t$,
    
    $$u_k(np^t)\equiv u_k(np^{t-1})\pmod{p^{3t}}.$$
    
    **Counterexample.** Take $k=p=5$ and $n=t=1$. The geometric-sum formula gives
    $$G_5(x)^5=\frac{(1-x^6)^{30}}{(1-x^5)^{25}(1-x)^5}.$$
    The factor $(1-x^6)^{30}$ contributes only its constant term in degrees at most five. In those degrees, $(1-x^5)^{-25}$ has coefficients given by $1+25x^5$. Hence $u_5(5)=\binom{9}{4}+25=151$. In the original quotient for $G_5$, the numerator and denominator have linear coefficients $6$ and $5$ and constant coefficients $1$, so $u_5(1)=6-5=1$. The difference is $150$, which has remainder $25$ modulo $125$.

## Source or original work

    Peter Bala, OEIS A351858. COMMENTS, the conjecture immediately after the definition of the sequence family, read together with the preceding paragraph on central binomial supercongruences. The AUTHOR field dates the sequence entry to February 27, 2022.

## Definitions and assumptions

    The parameters are integers with $k\ge 2$, $p\ge 5$ prime, and $n,t\ge 1$. The denominator of $G_k$ has constant coefficient one, so it is invertible over $\mathbb{Z}[[x]]$ and the extracted coefficients are integers. The bracket $[x^n]$ extracts the coefficient of degree $n$.
