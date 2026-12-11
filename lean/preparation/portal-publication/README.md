# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Algebraic independence of generalized quantum Zernike symmetries

## Original statement

    For every order and every coefficient choice in the assumptions, prove that the two triples
    $$ (\hat H_N,\hat C,\hat I_N)\qquad\text{and}\qquad (\hat H_N,\hat C,\hat I_N') $$
    are each algebraically independent. In this operator realization the algebraic independence of a triple is expressed using polynomial monomials with the operator factors in the displayed order. Precisely, for each $T\in\{\hat I_N,\hat I_N'\}$, prove that for every finitely supported family of complex numbers $(\lambda_{abc})_{(a,b,c)\in\mathbb{Z}_{\geq 0}^3}$,
    $$\sum_{a,b,c\geq 0}\lambda_{abc}\,\hat H_N^a \hat C^b T^c=0\quad\Longrightarrow\quad
    \lambda_{abc}=0\quad\text{for every }a,b,c\geq 0.$$
    The operator equality is on all polynomial wavefunctions in $V$. Equivalently, each family of ordered monomials is linearly independent over $\mathbb{C}$. The second part of the source conjecture asserts algebraic independence of these two triples and hence quantum superintegrability.

## Source or original work

    Rutwig Campoamor-Stursberg, Francisco J. Herranz, Danilo Latini, Ian Marquette and Alfonso Blasco, Generalized quantum Zernike Hamiltonians: Polynomial Higgs-type algebras and algebraic derivation of the spectrum, arXiv:2502.02491v2 (24 April 2026), Nonlinearity 39 (2026), 055008, DOI 10.1088/1361-6544/ae64a2. Section Five, page nineteen, Conjecture One part two, read with part one. Section Two, pages five and six, Equations Two dot One, Two dot Three, Two dot Five, Two dot Six and Two dot Seven define the operators and their correction terms. The paragraph following Equation Two dot Seven gives the independence assertion.

## Definitions and assumptions

    Let $N\geq 1$ be an integer and let each coefficient $\gamma_k\in\mathbb{C}$, for $1\leq k\leq N$, be arbitrary real or purely imaginary (including zero). Work in the algebraic differential-operator realization on $V=\mathbb{C}[q_1,q_2]$. Define the position and momentum operators on $V$ by
    $$\hat q_j f=q_j f,\qquad \hat p_j f=-i\frac{\partial f}{\partial q_j}\quad (j=1,2).$$
    Products of operators mean composition. Put
    $$\hat D=\hat q_1\hat p_1+\hat q_2\hat p_2,\qquad
    \hat H_N=\hat p_1^2+\hat p_2^2+\sum_{k=1}^N\gamma_k\hat D^k,$$
    $$\hat C=\hat q_1\hat p_2-\hat q_2\hat p_1.$$
    Let $S_N$ be the complex linear span of the normally ordered monomials
    $$\hat q_1^a\hat q_2^b\hat p_1^c\hat p_2^d,\qquad
    a,b,c,d\in\mathbb{Z}_{\geq 0},\quad a+b=c+d,\quad 1\leq a+b+c+d\leq 2N.$$
    Take any two additional symmetries $\hat I_N,\hat I_N'$ of the indicated form:
    $$\hat I_N-\hat p_2^2\in S_N,\qquad \hat I_N'-\hat p_1^2\in S_N,$$
    $$[\hat I_N,\hat H_N]=0,\qquad [\hat I_N',\hat H_N]=0,$$
    where $[A,B]=AB-BA$.
