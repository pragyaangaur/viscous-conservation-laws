# Momentum schedules at matched displacement budgets

For coefficients b in [0,1], initialize c and R at zero and iterate

    c_next = 1 + b c
    R_next = b R + 1 + b (1 + b) c²

Write C and B for the sums of the updated c and R values and M for the largest c. The sharp lower estimate is (M⁴ + 2M² + 3M)/6 ≤ B. The upper estimate is B ≤ (1 + 2M²) C. These scalar inequalities bound the accumulation of the quadratic forcing in an extrapolated-gradient update. They do not themselves bound the error from replacing a varying gradient with its initial value.

From this directory with Python 3, SymPy and mpmath installed, regenerate the four CSVs.

    python3 numeric.py
    python3 family.py
    python3 matched.py
    python3 crossover.py

The first script checks a normalized linear predictor and an active ReLU unit. The second isolates the schedule recurrences. The third compares inverse-power damping at a common displacement budget. The last varies the damping with the step size and tests periodic resets. At step 1e-10 the normalized predictor's drift divided by the squared realized budget is about 0.03327 and 0.13320 for reset periods 1000 and 2000 respectively.

With the existing Lean environment set up, run from the repository root

    cd lean
    lake env lean ../analyses/schedule-drift/Schedule.lean

The declarations peak_bounds and sharp_peak check the scalar estimates. The file also checks a schedule polynomial and conditional error propagation. These results do not certify the numerical trajectories or the general asymptotics.

## Cubic comparison and stopping budget

The same Lean command checks `cubic_bounds` and `cubic_upper`. The first proves the lower factor 23/48 and an upper bound on the sum after adding a nonnegative correction. The second removes that correction to bound the unmodified sum by six times the sum of cubes.

The theorem `stopped_peak` assumes a positive step and a horizon of at least one, with the next step exceeding the budget. It bounds the squared peak by twice the cumulative multiplier, the unused budget by s + √(2sd), and the scaled response sum between (sM²)²/6 and 3dsM². Index zero is the initial state. These finite inequalities are for the scalar recurrence.

## Vector estimates

Run `bash verify.sh` in this directory with the repository's Lean dependencies installed. It builds the pinned Nesterov module, checks Schedule.lean and then checks Trajectory.lean. The latter prints the axiom dependencies of seven results.

* `forward_peak` bounds the sum of the forward weight and the accumulated multiplier by twice the peak M. Their product is therefore at most M².
* `filtered_descent` controls the sum of normalized squared velocities using a scalar loss bound. For the extrapolated update, `uniform_drift` gives an absolute drift bound of 12‖A‖(L₀ − floor)sM² when sℓ(4M² − 3M) ≤ 1. It assumes a lower bound on the terminal loss, gradient difference bounds along the path and at the extrapolation, and a quadratic upper estimate for each loss increment. A common cap M and loss floor give the same bound at every horizon.
* `orbit_control` and `local_signed` use local gradient magnitude and variation bounds in the initial ball to control displacement and the signed quadratic drift. `matched_rate` gives two-sided estimates with the stated peak, budget and nondegeneracy hypotheses.
* `peak_limit` translates an eventual two-sided envelope into an equivalence of limits. Applying it to a particular schedule requires checking those hypotheses for the family.

The vector estimates assume the discrete NAG update with its symmetry and orthogonality hypotheses and coefficients in [0,1]. The smoothness arguments supplying the input inequalities and the schedule asymptotics remain separate from these checks.

OpenAI Codex prepared this analysis with review and methodological input from Anthropic Claude Opus 5.6. Codex added the trajectory proofs in a subsequent independent review.

## Algebra behind the estimates

Run `python3 identities.py` here. Requires SymPy. This checks the cubic comparison, the rational schedule recurrence, the filtered descent coefficient and the continuous crossover equations. The recurrence at step k updates entry k + 1 from the initial zero at entry 0. Applying the descent bound requires gradient control along both the iterate and extrapolation segments. The symbolic checks cover identities only. See the Lean files for the formal statements.
