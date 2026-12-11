# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the Cauchy exponential of the Hermite functional positive-definite?

## Original statement

    Let $H$ be the normalized Hermite functional on $\mathbb{R}[x]$ and let $E=e^H$ be its Cauchy exponential, as defined below. Chammam asks whether $E$ is positive-definite, that is, whether
    $$
    \forall p\in\mathbb{R}[x],\quad p\ne0\implies E(p^2)>0.
    $$
    The paper reports positive Hankel determinants through order 21. The question asks for strict positivity on polynomial squares of every degree.

## Source or original work

    Wathek Chammam, On the index of positivity of linear functionals: a complement to the Hermite case and new examples, arXiv 2611.33244v1, 24 November 2026. Question Seven dot Three in Section Seven, printed page nine.

## Definitions and assumptions

    All functionals are real-linear on the space of real polynomials. The functional $H$ is uniquely specified by
    $$
    H(x^{2k})=\frac{(2k)!}{4^k k!},\qquad H(x^{2k+1})=0\qquad(k\in\mathbb{Z}_{\ge0}).
    $$
    In particular, $H(1)=1$. Use the ordinary formal moment series
    $$
    G_H(t)=\sum_{n=0}^{\infty}H(x^n)t^n\in\mathbb{R}[[t]].
    $$
    By the Cauchy exponential identity, the real-linear functional $E$ has moment series $G_E(t)=\exp(G_H(t))$. Explicitly, the formal series with zero constant term in the exponential is $G_H(t)-1$, so
    $$
    G_E(t)=e\sum_{j=0}^{\infty}\frac{(G_H(t)-1)^j}{j!},\qquad
    E(x^n)=[t^n]G_E(t)\quad(n\ge0).
    $$
    Here $e=\exp(1)$, and $E(1)=e$. These moments determine $E$ on all real polynomials by linearity.
