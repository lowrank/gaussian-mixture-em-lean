# Population EM for merging Gaussian components

This Lean 4 project studies a finite Gaussian mixture fitted to a standard normal target by population expectation–maximization. Each component has its own weight, mean and variance. The Lean development proves identities for the exact update and several steps in the analysis of how components merge.

## Palomar statements

[Challenge.lean](Challenge.lean) states the seven results below using only mathlib imports. [Solution.lean](Solution.lean) proves them from the [proof library](GaussianMixtureEM). The [Comparator configuration](comparator.json) selects the declarations to replay. The [project metadata](formalization.yaml) records their correspondence with *Convergence rates and limiting profiles for merging Gaussian components under population EM*.

| Declaration in `GaussianMixtureEM.Palomar` | What the theorem proves |
| --- | --- |
| `univariate_update` | Given positive weights summing to one and positive variances, one EM step gives positive weights and variances. The updated mixture has mean zero and second raw moment one. |
| `coincident_update` | If all components start at the same Gaussian, one step takes every component to the target and preserves every weight. |
| `fourth_order_rigidity` | For two components of positive weight, vanishing of the first four Hermite coefficients forces both means and both variance offsets to vanish. |
| `two_point_coefficient` | On the normalized two-point branch, the second and third coefficients vanish and the fourth equals $-2-2\tau^2/3$. This gives the algebraic scale coefficient in (7.8). |
| `power_loss_bound` | If a nonnegative sequence satisfies $L_t-L_{t+1}\ge cL_t^{1+\gamma}$ with $c,\gamma>0$, then $L_t\le(c\gamma t)^{-1/\gamma}$ for every positive $t$. |
| `product_density` | Multiplying every fitted density and the target density by a common positive transverse density preserves the responsibilities and the KL divergence under the product law. |
| `product_update` | When the responsibilities depend only on the axial observation, the axial update agrees with the one-dimensional update. The transverse moments equal the target moments, and mixed covariances vanish. |

## Scope of the proofs

The manuscript's three main theorems remain to be formalized end to end.

- **Theorem 2.1 (global convergence).** The update is defined using mathlib's Gaussian density and integration against the standard normal law. The Gaussian integration-by-parts argument, compactness of the components with positive limiting weights, and stationarity of subsequential limits remain open in Lean.
- **Theorem 2.2 (sharp rates).** The scalar rate lemma assumes a one-step decrease. Applying it to the Gaussian likelihood and proving attainment near the quadrature initialization require further estimates.
- **Theorem 2.3 (limiting profile).** The two-component coefficient is determined from the normalized moment equations. Convergence to that profile and selection of the terminal weights remain open in Lean.

## Verification

The project pins Lean 4.35.0 and mathlib v4.35.0. To build and check the proof library, run

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

The seven `sorry` warnings come from the statements in `Challenge.lean`. The audit checks all public and private proof declarations, including the solutions, for dependence on axioms outside `propext`, `Classical.choice`, and `Quot.sound`.

On Linux with Bubblewrap user namespaces enabled, run the same sandboxed proof replay as GitHub CI with

```sh
./scripts/verify-comparator.sh
```

Comparator checks that the statements and their mathematical definitions agree, verifies the solution in Lean's kernel, and sends the proof export to con-ron and NanoDa.

## License

[Apache License, Version 2.0](LICENSE)
