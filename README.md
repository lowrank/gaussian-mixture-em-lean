# Population EM for over-specified Gaussian mixtures

This Lean 4 project studies population expectation–maximization (EM) with free weights, means and variances. The target can be a single Gaussian or a finite mixture of distinct Gaussians. The distinction matters for convergence.

With **one true Gaussian**, the manuscript proves convergence in forward KL from every admissible start, in any fixed dimension. It gives the sharp polynomial rates near a positive exact fit and, eventually, along any trajectory whose weights stay bounded away from zero. The global convergence theorem still needs a Lean proof.

With **several true Gaussians**, the sharp rate theorem in the manuscript is local and univariate. If all fitted components start identical, EM gives each the target mean and variance in one step and then stays there. Lean proves that this fixed point has strictly positive forward KL. Near a positive exact split, the manuscript gives parameter error $O(t^{-1/(4r-2)})$ and forward KL $O(t^{-2r/(2r-1)})$, where $r$ is the largest group size. Lean verifies the descent and last-crossing arguments described below. The full local theorem remains to be proved in Lean.

## Palomar statements

The independent challenge imports mathlib. The solution proves the nineteen statements from the proof library. The metadata records the source for each statement. [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Source alignment](formalization.yaml) · [Comparator](comparator.json)

### One true component

| Declaration in `GaussianMixtureEM.Palomar` | What the theorem proves |
| --- | --- |
| `univariate_update` | Given positive weights summing to one and positive variances, one EM step gives positive weights and variances. The updated mixture has mean zero and second raw moment one. |
| `coincident_update` | If all components start at the same Gaussian, one step takes every component to the target and preserves every weight. |
| `fourth_order_rigidity` | For two components of positive weight, vanishing of the first four Hermite coefficients forces both means and both variance offsets to vanish. |
| `two_point_coefficient` | On the normalized two-point branch, the second and third coefficients vanish and the fourth equals $-2-2\tau^2/3$. This gives the algebraic scale coefficient in (7.8). |
| `power_loss_bound` | If a nonnegative sequence satisfies $L_t-L_{t+1}\ge cL_t^{1+\gamma}$ with $c,\gamma>0$, then $L_t\le(c\gamma t)^{-1/\gamma}$ for every positive $t$. |
| `product_density` | Multiplying every fitted density and the target density by a common positive transverse density preserves the responsibilities and the KL divergence under the product law. |
| `product_update` | When the responsibilities depend only on the axial observation, the axial update agrees with the one-dimensional update. The transverse moments equal the target moments, and mixed covariances vanish. |

### Several true components

| Declaration in `GaussianMixtureEM.Palomar` | What the theorem proves |
| --- | --- |
| `mixture_em_update` | Every valid initial fit has one infinite EM trajectory. Each step preserves positivity and matches the target's first two raw moments. |
| `exact_fit_stationary` | Every exact density fit stays fixed with zero forward KL. |
| `coincident_mixture_obstruction` | For every target with at least two distinct true Gaussians, a coincident start reaches a stationary fit of positive KL in one step. |
| `split_trajectories` | Duplicating labels in prescribed positive proportions preserves the fitted law and the grouped error at every iterate. Group sizes may differ. |
| `mixture_kl_decrease` | The forward KL is finite and its one-step decrease dominates the sum of the discrete weight KL and the updated-weighted component KL divergences. |
| `gaussian_location_jets` | Location derivatives of any finite orders, divided by the target density, are square-integrable and linearly independent in the target mixture’s $L^2$ space. Equal means with different variances are included. |
| `two_shape_rank` | For two distinct shapes the first four moment coefficients have a nonsingular Jacobian. The proof differentiates each coefficient and evaluates the determinant. |
| `ou_generator` | The derivative of the fitted density along the Ornstein–Uhlenbeck flow equals its second spatial derivative plus the derivative of $xq(x)$. |
| `local_descent_rates` | Local squared-step and slope estimates keep the iterates in a ball and imply summable path length, convergence and the upper rates. |
| `last_crossing_bound` | A scale satisfying the invariant-region estimates has the matching lower bound after a factor-two decrease, even if the scale is nonmonotone. |
| `quadratic_em_step` | On a box with updated weights bounded below and variances bounded above, the forward KL decrease controls each squared change in a weight, mean or variance with an explicit constant. |
| `local_mixture_rates` | For the actual EM updates, local estimates on the slope and grouped error imply convergence to a positive exact split with finite path length. The largest group sets both exponents. |

### What remains in Lean

For several true components, the complete statement uses the actual EM iterates, grouped error and forward KL, and includes attainment at every prescribed positive split. It is recorded as a proposition. The conditional upper bound proves that every fitted mean and variance converges to its assigned target and that every group recovers its target mass. The terminal weights within a group may depend on the start. [Statement and conditional upper bound](GaussianMixtureEM/RateStatement.lean)

The missing steps include uniform Taylor estimates, the moment-rank theorem for three or more distinct shapes, and the gradient and error inequalities for arbitrary positive splits. For the lower bound, the invariant region and the selection of a trajectory converging to the prescribed split still need proofs.

For the single-target manuscript, three main results remain to be formalized end to end.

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

Only the independent specification in `Challenge.lean` uses `sorry` for its nineteen target statements. Every solution and proof-library declaration is checked without `sorry`. The audit checks all public and private proof declarations, including the solutions, for dependence on axioms outside `propext`, `Classical.choice`, and `Quot.sound`.

On Linux with Bubblewrap user namespaces enabled, run the same sandboxed proof replay as GitHub CI with

```sh
./scripts/verify-comparator.sh
```

Comparator checks that the statements and their mathematical definitions agree, verifies the solution in Lean's kernel, and sends the proof export to con-ron and NanoDa.

## License

[Apache License, Version 2.0](LICENSE)
