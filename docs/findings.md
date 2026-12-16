# Research log

## Lemma 2.1. Abel identity and the logarithmic limit

[Zenodo 23018445](https://doi.org/10.5281/zenodo.23018445) · `prime_perturbations_publication/prime_perturbations_polynomial_observations_en.tex`, lines 304–311 (PDF p. 8)

[`abel_identity`](../PrimePerturbations.lean#L84) · [`coefficients`](../PrimePerturbations.lean#L45) · [`weighted_limit`](../PrimePerturbations.lean#L95) · [`logarithmic_limit`](../PrimePerturbations.lean#L114)

Both means use samples numbered from one. For $N=n+1$, the upper endpoint has coefficient $1/H_N$ and the earlier averages $B(k)$ have coefficients $1/((k+1)H_N)$ for $1\le k<N$. The coefficient theorem proves strict positivity and total mass one, including $N=1$. The identity follows by summing the relation

$$
\frac{b_{k+1}}{k+1}=B(k+1)-B(k)+\frac{B(k)}{k+1}.
$$

The proof sets $B(0)=0$ and never reads the zeroth observation. It follows the discrete calculation in the article, also used for complex window averages in [the affine inverse project](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/AffineElliott/Harmonic.lean).

For convergence, apply the weighted limit to $u_k=B(k)$ with weight $1/(k+1)$. The remaining endpoint $B(N)/H_N$ tends to zero. More generally, for any nonnegative weights with divergent total mass, summing $w_k(u_k-x)=o(w_k)$ gives an error of smaller order than the total weight. This argument needs only convergence of the averages. It covers real and complex inputs and needs no completeness hypothesis.

## Remaining work

The proof transfers a given limit. Establishing the limits, obstructions and prime incidence estimates for specific multiplicative sequences remains separate.

See the [source concordance](concordance.md) for the other statements. The count of named Lean declarations is independent of the number of numbered results in the article.
