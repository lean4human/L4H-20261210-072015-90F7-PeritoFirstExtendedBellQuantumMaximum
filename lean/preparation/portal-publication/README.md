# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The exact quantum maximum of Perito et al.’s first extended Bell functional

## Original statement

    For each integer $d\ge 2$, show that the maximum quantum value of the first extended Bell functional $\bar I_d$ in Eq. (10) is
    $$
    \frac{2}{\sin(\pi/(2d))}+1.
    $$
    In other words, prove the upper bound for all strategies and show that at least one strategy attains it for every $d$.

## Source or original work

    Ignacio Perito, Raffaele D’Avino, Michał Jung, Piotr Mironowicz, Antonio Acín, and Remigiusz Augusiak, Bell inequalities tailored to optimal global randomness certification, arXiv:2606.21362v3 (21 July 2026). DOI 10.48550/arXiv.2606.21362. § III.B, Eq. (10) and the maximal-value clause of Conjecture 2, p. 4. The printed clause has an extra factor $d$ in the denominator. Eq. (10), Eq. (17), and the strategy with $B_d=Z^\dagger$ in the paragraph immediately before Conjecture 2 give the intended value $2/\sin(\pi/(2d))+1$.

## Definitions and assumptions

    Let $d\ge 2$ be an integer and $\omega=\exp(2\pi i/d)$. Alice has settings $x\in\{0,1\}$ and Bob has settings $y\in\{0,\ldots,d\}$. Each measurement has $d$ possible outcomes. The local Hilbert spaces $\mathbb C^n$ and $\mathbb C^m$ have arbitrary finite dimensions. The projective measurements are represented by unitary matrices $A_x$ and $B_y$ with $A_x^d=I$ and $B_y^d=I$. The shared state $\rho$ is positive semidefinite with trace one on $\mathbb C^n\otimes\mathbb C^m$. Finite-dimensional POVMs give the same set of correlations by local Naimark dilation. The expectation is
    
    $$
    S_d=\sum_{x=0}^{1}\sum_{y=0}^{d-1}\omega^{xy}A_x\otimes B_y+A_0\otimes B_d,
    \qquad
    \langle\bar I_d\rangle_\rho
    =\operatorname{tr}\!\left(\rho\,\frac{S_d+S_d^\dagger}{2}\right)
    =\operatorname{Re}\operatorname{tr}(\rho S_d).
    $$

## Source attribution

Authors: Ignacio Perito, Raffaele D’Avino, Michał Jung, Piotr Mironowicz, Antonio Acín, Remigiusz Augusiak

Location: § III.B, Eq. (10) and the maximal-value clause of Conjecture 2, p. 4. The printed clause has an extra factor $d$ in the denominator. Eq. (10), Eq. (17), and the strategy with $B_d=Z^\dagger$ in the paragraph immediately before Conjecture 2 give the intended value $2/\sin(\pi/(2d))+1$.

Perito, D’Avino, Jung, Mironowicz, Acín, and Augusiak give the first extended functional and the attaining strategy in § III.B. They prove the $d=2$ maximum in § II.A and give numerical evidence for the general bound through the unextended functional. The fixed TrureTuring theorem gives the sharp upper bound for $I_d$. The added term in Eq. (10) contributes at most $1$, attained by the paper’s choice $B_d=Z^\dagger$ on its maximally entangled state.

Previous manuscript commit: `d99862ebc422f2a60ca34d73ac6ad9412f88569e`

## 中文题面

证明对每个整数 $d\ge 2$，式 (10) 所定义的第一族扩展 Bell 泛函 $\bar I_d$ 的最大量子值为
$$
\frac{2}{\sin(\pi/(2d))}+1.
$$
也就是说，证明该上界适用于所有策略，并且每个 $d$ 都至少有一种策略达到该上界。
