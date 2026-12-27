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

OpenAI Codex prepared this analysis with review and methodological input from Anthropic Claude Opus 5.6.
