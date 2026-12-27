import ViscosityML.Nesterov
import Schedule

/-!
# Finite estimates for quadratic drift under arbitrary momentum schedules

The dependency order is as follows.

* Forward weights control the contribution of each velocity. A scalar
  filter accounts for the error from evaluating gradients off the iterate.
* The global theorem uniform_drift uses two gradient differences and
  one Taylor upper bound. Both M = 1 and zero smoothness are allowed.
* The local theorem local_signed starts with bounds on the ball and
  proves the displacement and signed drift errors on the vector orbit.
* The finite theorem matched_rate applies the scalar inequalities from
  Schedule to a stopped orbit. The last theorem peak_limit treats an
  arbitrary family satisfying the resulting two-sided inequality.

In c, R, velocity, weight and previousD, zero is the initial state and
k+1 represents paper index k. The sequence β is unshifted.
-/

namespace Schedule
open Finset

/-- c i and W i denote the backward and forward weights at paper index i-1.
    The forward recursion and its last value suffice. -/
theorem forward_peak (β c W : ℕ → ℝ) (N : ℕ) (M : ℝ)
    (hM : 1 ≤ M) (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1)
    (hc : ∀ k, c (k+1) = 1 + β k * c k)
    (hpos : ∀ i, 1 ≤ i → i ≤ N → 1 ≤ c i)
    (hbound : ∀ k ≤ N, c k ≤ M) (last : W N = 1)
    (hw : ∀ k, 1 ≤ k → k < N → W k = 1 + β k * W (k+1)) :
    ∀ i, 1 ≤ i → i ≤ N → c i + W i ≤ 2*M ∧ c i * W i ≤ M^2 := by
  have aux (m i : ℕ) (hi : 1 ≤ i) (he : i + m = N) : c i + W i ≤ 2*M := by
    induction m generalizing i with
    | zero =>
      have e : i = N := by omega
      rw [e, last]
      linarith only [hbound N le_rfl, hM]
    | succ m ih =>
      have hi' : i < N := by omega
      have next := ih (i+1) (by omega) (by omega)
      have gap : 0 ≤ 2*M - c i - c (i+1) := by
        linarith only [hbound i hi'.le, hbound (i+1) hi']
      rw [hw i hi hi']
      linarith only [mul_nonneg (sub_nonneg.mpr (hb i).2) gap,
        mul_le_mul_of_nonneg_left next (hb i).1, hc i]
  intro i hi hi'
  have h := aux (N-i) i hi (by omega)
  refine ⟨h, ?_⟩
  have pos : 0 ≤ c i := by
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (hpos i hi hi')
  linarith only [mul_le_mul_of_nonneg_left h pos, sq_nonneg (M-c i)]

/-- One scalar filter step. This form also holds when M = 1. -/
private lemma filter_step (M a z z' : ℝ) (hM : 1 ≤ M)
    (hz : M*z' = (M-1)*z+a) :
    2*z*a ≤ 2*a^2 + M*(z^2 - z'^2) := by
  have hm : 0 < M := by linarith
  apply le_of_mul_le_mul_left _ hm
  have aux : (M*z')^2 = ((M-1)*z+a)^2 := congrArg (fun x : ℝ => x^2) hz
  linarith only [aux, mul_nonneg (show 0 ≤ 2*M-1 by linarith) (sq_nonneg (z-a))]

/-- Conditional scalar descent. The loss increment bound is a hypothesis,
    obtained from the two segment assumptions by a vector estimate on paper. -/
theorem filtered_descent (a z L : ℕ → ℝ) (N : ℕ) (M s ℓ floor : ℝ)
    (hM : 1 ≤ M) (hs : 0 < s) (hl : 0 ≤ ℓ)
    (safe : s*ℓ*(4*M^2 - 3*M) ≤ 1) (z0 : z 0 = 0)
    (hz : ∀ k < N, M*z (k+1) = (M-1)*z k+a k)
    (step : ∀ k < N, L (k+1) - L k ≤
      -(1/s-ℓ*M/2)*(a k)^2 + 2*ℓ*M*(M-1)*z k*a k)
    (lower : floor ≤ L N) :
    (∑ k ∈ range N, (a k)^2) ≤ 2*s*(L 0-floor) := by
  let K := ℓ*M^2*(M-1)
  have hm : 0 ≤ M := by linarith
  have hk : 0 ≤ K := mul_nonneg (mul_nonneg hl (sq_nonneg M)) (sub_nonneg.mpr hM)
  have h (n : ℕ) (hn : n ≤ N) :
      (∑ k ∈ range n, (a k)^2) ≤ 2*s*(L 0 - L n - K*(z n)^2) := by
    induction n with
    | zero => simp [z0]
    | succ n ih =>
      have hn' : n < N := hn
      have h1 := mul_le_mul_of_nonneg_left (filter_step M (a n) (z n) (z (n+1))
        hM (hz n hn')) (mul_nonneg (mul_nonneg (mul_nonneg hs.le hl) hm)
          (sub_nonneg.mpr hM))
      have h2 := mul_le_mul_of_nonneg_left (step n hn') hs.le
      have h3 : s * (1/s) = 1 := by field_simp
      have h4 := congrArg (fun v : ℝ => v * (a n)^2) h3
      rw [sum_range_succ]
      dsimp [K] at *
      linarith only [h1, h2, h4, ih hn'.le, mul_le_mul_of_nonneg_right safe (sq_nonneg (a n))]
  linarith only [h N le_rfl, mul_le_mul_of_nonneg_left lower hs.le,
    mul_nonneg (mul_nonneg hs.le hk) (sq_nonneg (z N))]

end Schedule

namespace Schedule
open Finset

/-- The shifted majorant U_i = |D_i| + 4 A ‖v_i‖² avoids moving
    the predecessor term to a separate sum. The endpoint W N = 1
    makes the terminal correction zero. -/
theorem weighted_drift (β c W U a D : ℕ → ℝ) (N : ℕ) (M A : ℝ)
    (ha : 0 ≤ A) (hW : ∀ k < N, 0 ≤ W (k+1))
    (hw : ∀ k < N, W k = 1 + β k * W (k+1)) (last : W N = 1)
    (cap : ∀ k < N, c (k+1) * W (k+1) ≤ M^2)
    (u0 : U 0 = 0) (hu : ∀ k < N, |D k| ≤ U (k+1))
    (recU : ∀ k < N, U (k+1) ≤ β k * U k + 6*A*c (k+1)*(a k)^2) :
    |∑ k ∈ range N, D k| ≤ 6*A*M^2*∑ k ∈ range N, (a k)^2 := by
  have upper (n : ℕ) (hn : n ≤ N) :
      (∑ k ∈ range n, |D k|) + (W n - 1)*U n ≤
        6*A*M^2*∑ k ∈ range n, (a k)^2 := by
    induction n with
    | zero => simp [u0]
    | succ n ih =>
      have h : n < N := hn
      rw [sum_range_succ, sum_range_succ]
      have h1 := ih h.le
      rw [hw n h] at h1
      linarith only [h1, hu n h, mul_le_mul_of_nonneg_left (recU n h) (hW n h),
        mul_le_mul_of_nonneg_left (cap n h) (show 0 ≤ 6*A*(a n)^2 by positivity)]
  apply le_trans (abs_sum_le_sum_abs _ _)
  simpa [last] using upper N le_rfl

/-- Scalar part of the residual induction. The estimate of the current gradient
    error uses the previous iterate and extrapolation segments. -/
lemma residual_step (M s ℓ b c d z t a : ℝ)
    (hM : 1 ≤ M) (hs : 0 < s) (hl : 0 ≤ ℓ) (hb : 0 ≤ b)
    (hc : 1 ≤ c) (hd : d = 1 + b*c) (hcap : d ≤ M)
    (hz : 0 ≤ z) (ha : 0 ≤ a) (ht : M*t = (M-1)*z+a) :
    b * (s*c*2*ℓ*Real.sqrt M*(M-1)*z) +
      (s*b*c+s*b) * ℓ * (Real.sqrt M*a) ≤
      s*d*2*ℓ*Real.sqrt M*(M-1)*t := by
  have hm : 0 < M := by linarith
  have old : b*c+b ≤ 2*(d-1) := by
    linarith only [hd, mul_le_mul_of_nonneg_left hc hb]
  have h : M*(d-1) ≤ d*(M-1) := by linarith only [hcap]
  have hr : b*c = d-1 := by linarith only [hd]
  have step : b*c*(M-1)*z+(b*c+b)*a/2 ≤ d*(M-1)*t := by
    apply le_of_mul_le_mul_left _ hm
    rw [hr]
    rw [hr] at old
    have ht' := congrArg (fun u : ℝ => d*(M-1)*u) ht
    have m1 : 0 ≤ M-1 := by linarith
    linarith only [mul_le_mul_of_nonneg_right old (mul_nonneg hm.le ha),
      mul_le_mul_of_nonneg_right h (show 0 ≤ (M-1)*z+a by positivity), ht']
  linarith only [mul_le_mul_of_nonneg_left step (show 0 ≤ 2*s*ℓ*Real.sqrt M by positivity)]

end Schedule

namespace Schedule
noncomputable section
open scoped RealInnerProductSpace

def weight (β : ℕ → ℝ) (N i : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 1 (fun m w => 1 + β (N-(m+1)) * w) (N-i)

lemma weight_last (β : ℕ → ℝ) (N : ℕ) : weight β N N = 1 := by
  unfold weight
  rw [Nat.sub_self]
  rfl

lemma weight_rec (β : ℕ → ℝ) (N i : ℕ) (hi : i < N) :
    weight β N i = 1 + β i * weight β N (i+1) := by
  unfold weight
  rw [show N - i = N - (i+1) + 1 by omega]
  simp only
  rw [show N - (N - (i+1) + 1) = i by omega]

lemma weight_pos (β : ℕ → ℝ) (N : ℕ) (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1) :
    ∀ i ≤ N, 0 ≤ weight β N i := by
  have aux (n i : ℕ) (h : i+n=N) : 0 ≤ weight β N i := by
    induction n generalizing i with
    | zero =>
      have e : i=N := by omega
      rw [e, weight_last]
      norm_num
    | succ n ih =>
      rw [weight_rec β N i (by omega)]
      exact add_nonneg zero_le_one (mul_nonneg (hb i).1 (ih (i+1) (by omega)))
  exact fun i hi => aux (N-i) i (by omega)

def filterAux (M : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => ((M-1)*filterAux M a k+a k)/M

lemma filter_pos (M : ℝ) (a : ℕ → ℝ) (hM : 1 ≤ M) (ha : ∀ k, 0 ≤ a k) :
    ∀ k, 0 ≤ filterAux M a k := by
  have hm : 0 ≤ M-1 := by linarith
  intro k
  induction k with
  | zero => simp [filterAux]
  | succ k ih =>
    rw [filterAux]
    exact div_nonneg (add_nonneg (mul_nonneg hm ih) (ha k)) (by linarith)

lemma filter_rec (M : ℝ) (a : ℕ → ℝ) (hM : 1 ≤ M) (k : ℕ) :
    M * filterAux M a (k+1) = (M-1)*filterAux M a k+a k := by
  have h : 0 < M := by linarith
  rw [filterAux]
  field_simp

lemma coeff_pos (β c : ℕ → ℝ) (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1)
    (c0 : c 0 = 0) (hc : ∀ k, c (k+1) = 1 + β k * c k) : ∀ k, 1 ≤ c (k+1) := by
  intro k
  induction k with
  | zero => simp [hc, c0]
  | succ k ih =>
    rw [hc (k+1)]
    exact le_add_of_nonneg_right (mul_nonneg (hb _).1 (zero_le_one.trans ih))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def velocity (θ : ℕ → E) : ℕ → E
  | 0 => 0
  | k+1 => θ (k+1) - θ k

lemma velocity_rec {A : E →L[ℝ] E} {β : ℕ → ℝ} {s : ℝ} {θ y g : ℕ → E}
    (h : ViscosityML.NAG A β s θ y g) (k : ℕ) :
    velocity θ (k+1) = β k • velocity θ k - s • g k := by
  cases k with
  | zero =>
    change θ (0 + 1) - θ 0 = β 0 • (0 : E) - s • g 0
    rw [h.step, h.extrap0, smul_zero]
    abel
  | succ k =>
    rw [velocity, h.step, h.extrap, velocity]
    abel

def normalized (c : ℕ → ℝ) (θ : ℕ → E) (k : ℕ) := ‖velocity θ (k+1)‖ / Real.sqrt (c (k+1))

omit [InnerProductSpace ℝ E] in
lemma normalized_pos (c : ℕ → ℝ) (θ : ℕ → E) (k : ℕ) :
    0 ≤ normalized c θ k := by unfold normalized; positivity

omit [InnerProductSpace ℝ E] in
lemma velocity_sq (c : ℕ → ℝ) (θ : ℕ → E) (k : ℕ) (hc : 1 ≤ c (k+1)) :
    ‖velocity θ (k+1)‖^2 = c (k+1)*(normalized c θ k)^2 := by
  have h : 0 < c (k+1) := by linarith
  rw [normalized, div_pow, Real.sq_sqrt h.le]
  field_simp

omit [InnerProductSpace ℝ E] in
lemma velocity_le (c : ℕ → ℝ) (θ : ℕ → E) (k : ℕ) (M : ℝ)
    (hc : 1 ≤ c (k+1)) (hi : c (k+1) ≤ M) :
    ‖velocity θ (k+1)‖ ≤ Real.sqrt M * normalized c θ k := by
  have h : 0 < c (k+1) := by linarith
  calc
    _ = Real.sqrt (c (k+1)) * normalized c θ k := by
      rw [normalized]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hi) (normalized_pos ..)

end
end Schedule

namespace Schedule
noncomputable section
open scoped RealInnerProductSpace
open ViscosityML Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : E →L[ℝ] E} {β : ℕ → ℝ} {s : ℝ} {θ y g : ℕ → E}

def previousD (A : E →L[ℝ] E) (θ : ℕ → E) : ℕ → ℝ
  | 0 => 0
  | k+1 => Dnag A θ k

def envelope (A : E →L[ℝ] E) (θ : ℕ → E) (k : ℕ) :=
  |previousD A θ k| + 4*‖A‖*‖velocity θ k‖^2

lemma abs_quad (A : E →L[ℝ] E) (v : E) : |Q A v| ≤ ‖A‖*‖v‖^2 := by
  calc
    _ ≤ ‖v‖ * ‖A v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)
    _ = _ := by ring

lemma drift_step (h : NAG A β s θ y g) (k : ℕ) :
    Dnag A θ k = β k * previousD A θ k +
       β k * (1 + β k) * Q A (velocity θ k) + Q A (s • g k) := by
  rw [Q_smul]
  cases k with
  | zero => simp [D_zero h, previousD, velocity, Fnag, Q]
  | succ k =>
    rw [D_succ h, previousD, velocity, Fnag]
    unfold Q
    ring

lemma velocity_quad (h : NAG A β s θ y g) (k : ℕ) (hb : 0 ≤ β k) :
    ‖s • g k‖^2 ≤ 2*(β k)^2*‖velocity θ k‖^2 + 2*‖velocity θ (k+1)‖^2 := by
  have eq : s • g k = β k • velocity θ k - velocity θ (k+1) := by
    rw [velocity_rec h]; abel
  have h1 := norm_sub_le (β k • velocity θ k) (velocity θ (k+1))
  rw [← eq, norm_smul (β k), Real.norm_of_nonneg hb] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith only [h2, sq_nonneg (β k * ‖velocity θ k‖ - ‖velocity θ (k+1)‖)]

lemma envelope_rec (h : NAG A β s θ y g) (k : ℕ)
    (hb : 0 ≤ β k ∧ β k ≤ 1) :
    envelope A θ (k+1) ≤ β k * envelope A θ k + 6*‖A‖*‖velocity θ (k+1)‖^2 := by
  have h1 := abs_add_le (β k * previousD A θ k +
    β k * (1 + β k) * Q A (velocity θ k)) (Q A (s • g k))
  have h2 := abs_add_le (β k * previousD A θ k) (β k * (1 + β k) * Q A (velocity θ k))
  have coeff : 0 ≤ β k * (1 + β k) := mul_nonneg hb.1 (add_nonneg zero_le_one hb.1)
  rw [abs_mul, abs_of_nonneg hb.1, abs_mul (β k * (1 + β k)), abs_of_nonneg coeff] at h2
  have h3 : β k + 3 * (β k)^2 ≤ 4 * β k := by nlinarith [hb.1, hb.2]
  unfold envelope
  rw [previousD, drift_step h]
  linarith only [h1, h2, mul_le_mul_of_nonneg_left (abs_quad A (velocity θ k)) coeff,
    abs_quad A (s • g k), mul_le_mul_of_nonneg_left (velocity_quad h k hb.1) (norm_nonneg A),
    mul_le_mul_of_nonneg_right h3 (show 0 ≤ ‖A‖ * ‖velocity θ k‖^2 by positivity)]

theorem drift_by_normalized (h : NAG A β s θ y g) (c : ℕ → ℝ) (N : ℕ) (M : ℝ)
    (hM : 1 ≤ M) (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1)
    (c0 : c 0 = 0) (hc : ∀ k, c (k+1) = 1 + β k * c k)
    (cap : ∀ k ≤ N, c k ≤ M) :
    |Q A (θ N) - Q A (θ 0)| ≤ 6*‖A‖*M^2*∑ k ∈ range N, (normalized c θ k)^2 := by
  have hpos := coeff_pos β c hb c0 hc
  have hp : ∀ i, 1 ≤ i → i ≤ N → 1 ≤ c i := by
    intro i hi _
    cases i with
    | zero => omega
    | succ i => exact hpos i
  have ctrl := forward_peak β c (weight β N) N M hM hb hc hp cap (weight_last β N)
    (fun k _ hk => weight_rec β N k hk)
  rw [drift_nag_sum]
  apply weighted_drift β c (weight β N) (envelope A θ) (normalized c θ) (Dnag A θ)
    N M ‖A‖ (norm_nonneg A) (fun k hk => weight_pos β N hb (k+1) hk)
    (weight_rec β N) (weight_last β N) (fun k hk => (ctrl (k+1) (by omega) hk).2)
  · simp [envelope, previousD, velocity]
  · intro k _
    simp only [envelope, previousD]
    exact le_add_of_nonneg_right (by positivity)
  · intro k _
    have h1 := envelope_rec h k (hb k)
    rw [velocity_sq c θ k (hpos k)] at h1
    linarith only [h1]

end
end Schedule

namespace Schedule
noncomputable section
open scoped RealInnerProductSpace
open ViscosityML Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : E →L[ℝ] E} {β : ℕ → ℝ} {s : ℝ} {θ y g : ℕ → E}

def residual (c : ℕ → ℝ) (θ u : ℕ → E) (s : ℝ) (k : ℕ) :=
  (s*c (k+1)) • u k + velocity θ (k+1)

/-- u denotes the gradient at the iterates. g denotes the gradient at the
    extrapolated points. Only the endpoint bounds are used in this estimate. -/
lemma residual_bound (h : NAG A β s θ y g) (c : ℕ → ℝ) (u : ℕ → E)
    (N : ℕ) (M ℓ : ℝ) (hM : 1 ≤ M) (hs : 0 < s) (hl : 0 ≤ ℓ)
    (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1)
    (c0 : c 0 = 0) (hc : ∀ k, c (k+1) = 1 + β k * c k)
    (cap : ∀ k ≤ N, c k ≤ M)
    (path : ∀ k < N, ‖u (k+1) - u k‖ ≤ ℓ*‖velocity θ (k+1)‖)
    (extrap : ∀ k < N, ‖u k - g k‖ ≤ ℓ*β k*‖velocity θ k‖) :
    ∀ k < N, ‖residual c θ u s k‖ ≤
      s*c (k+1)*2*ℓ*Real.sqrt M*(M-1)*filterAux M (normalized c θ) k := by
  have pos := coeff_pos β c hb c0 hc
  have aux := filter_pos M (normalized c θ) hM (normalized_pos c θ)
  intro k
  induction k with
  | zero =>
    intro hk
    have hu : u 0 = g 0 := by
      have hh := extrap 0 hk
      simp only [velocity, norm_zero, mul_zero] at hh
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
    unfold residual
    rw [velocity_rec h]
    simp [hc, c0, filterAux, velocity, hu]
  | succ k ih =>
    intro hk
    have hk' : k < N := by omega
    have hp : 0 ≤ c (k+1) := zero_le_one.trans (pos k)
    have hp' := (hb (k+1)).1
    have ident : residual c θ u s (k+1) =
        β (k+1) • residual c θ u s k +
        (s*β (k+1)*c (k+1)) • (u (k+1)-u k) + s • (u (k+1)-g (k+1)) := by
      unfold residual
      rw [velocity_rec h (k+1), hc (k+1)]
      module
    have raw : ‖residual c θ u s (k+1)‖ ≤
        β (k+1)*‖residual c θ u s k‖ +
        (s*β (k+1)*c (k+1))*‖u (k+1)-u k‖ + s*‖u (k+1)-g (k+1)‖ := by
      rw [ident]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add_left (norm_add_le _ _) _).trans ?_
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hp',
        Real.norm_of_nonneg (show 0 ≤ s * β (k+1) * c (k+1) by positivity),
        Real.norm_of_nonneg hs.le]
    have hv := velocity_le c θ k M (pos k) (cap (k+1) hk')
    have hstep := residual_step M s ℓ (β (k+1)) (c (k+1)) (c (k+1+1))
      (filterAux M (normalized c θ) k) (filterAux M (normalized c θ) (k+1))
      (normalized c θ k) hM hs hl hp' (pos k) (hc (k+1)) (cap (k+1+1) hk)
      (aux k) (normalized_pos ..) (filter_rec M (normalized c θ) hM k)
    linarith only [hstep, raw, mul_le_mul_of_nonneg_left (ih hk') hp',
      mul_le_mul_of_nonneg_left (path k hk') (show 0 ≤ s*β (k+1)*c (k+1) by positivity),
      mul_le_mul_of_nonneg_left (extrap (k+1) hk) hs.le,
      mul_le_mul_of_nonneg_left hv (show 0 ≤ (s*β (k+1)*c (k+1)+s*β (k+1))*ℓ by positivity)]

end
end Schedule

namespace Schedule
noncomputable section
open scoped RealInnerProductSpace
open ViscosityML Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : E →L[ℝ] E} {β : ℕ → ℝ} {s : ℝ} {θ y g : ℕ → E}

lemma loss_increment (s ℓ M c a z d : ℝ) (u v : E) (hs : 0 < s)
    (hl : 0 ≤ ℓ) (hM : 1 ≤ M) (hc : 1 ≤ c) (cap : c ≤ M)
    (hz : 0 ≤ z) (he : ‖(s*c) • u + v‖ ≤ s*c*2*ℓ*Real.sqrt M*(M-1)*z)
    (hv : ‖v‖ ≤ Real.sqrt M*a) (hv2 : ‖v‖^2 = c*a^2)
    (hd : d ≤ ⟪u,v⟫ + ℓ/2*‖v‖^2) :
    d ≤ -(1/s-ℓ*M/2)*a^2 + 2*ℓ*M*(M-1)*z*a := by
  have hp : 0 < c := by linarith
  have hm : 0 ≤ M-1 := by linarith
  have hm' : 0 ≤ M := by linarith
  have hip : ⟪(s*c) • u + v,v⟫ ≤ (s*c*2*ℓ*Real.sqrt M*(M-1)*z)*(Real.sqrt M*a) := by
    apply (le_abs_self _).trans
    apply (abs_real_inner_le_norm _ _).trans
    exact mul_le_mul he hv (norm_nonneg _) (by positivity)
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv2] at hip
  have hprod : (s*c*2*ℓ*Real.sqrt M*(M-1)*z)*(Real.sqrt M*a) =
      (s*c)*(2*ℓ*M*(M-1)*z*a) := by
    calc
      _ = s*c*2*ℓ*(Real.sqrt M)^2*(M-1)*z*a := by ring
      _ = _ := by rw [Real.sq_sqrt hm']; ring
  rw [hprod] at hip
  have hterm : ⟪u,v⟫ ≤ -(1/s)*a^2 + 2*ℓ*M*(M-1)*z*a := by
    apply le_of_mul_le_mul_left _ (mul_pos hs hp)
    have id : s * (1/s) = 1 := by field_simp
    linarith only [hip, congrArg (fun r : ℝ => r * c * a^2) id]
  rw [hv2] at hd
  linarith only [hd, hterm, mul_le_mul_of_nonneg_right cap (show 0 ≤ ℓ*a^2 by positivity)]

/-- Finite-horizon drift estimate for an arbitrary momentum schedule.
    The endpoint gradient bounds and one-step Taylor inequality follow on
    paper from Lipschitz smoothness along the two indicated segments.
    No asymptotic assertion or differentiation is built into this theorem. -/
theorem uniform_drift (h : NAG A β s θ y g) (c : ℕ → ℝ) (u : ℕ → E)
    (L : ℕ → ℝ) (N : ℕ) (M ℓ floor : ℝ)
    (hM : 1 ≤ M) (hs : 0 < s) (hl : 0 ≤ ℓ)
    (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1)
    (c0 : c 0 = 0) (hc : ∀ k, c (k+1) = 1 + β k * c k)
    (cap : ∀ k ≤ N, c k ≤ M)
    (safe : s*ℓ*(4*M^2 - 3*M) ≤ 1)
    (path : ∀ k < N, ‖u (k+1) - u k‖ ≤ ℓ*‖velocity θ (k+1)‖)
    (extrap : ∀ k < N, ‖u k - g k‖ ≤ ℓ*β k*‖velocity θ k‖)
    (descent : ∀ k < N, L (k+1) - L k ≤
      ⟪u k,velocity θ (k+1)⟫ + ℓ/2*‖velocity θ (k+1)‖^2)
    (lower : floor ≤ L N) :
    |Q A (θ N) - Q A (θ 0)| ≤ 12*‖A‖*(L 0-floor)*s*M^2 := by
  have pos := coeff_pos β c hb c0 hc
  have err := residual_bound h c u N M ℓ hM hs hl hb c0 hc cap path extrap
  let a := normalized c θ
  let z := filterAux M a
  have inc (k : ℕ) (hk : k < N) : L (k+1)-L k ≤
      -(1/s-ℓ*M/2)*(a k)^2 + 2*ℓ*M*(M-1)*z k*a k := by
    exact loss_increment s ℓ M (c (k+1)) (a k) (z k) _ (u k) (velocity θ (k+1))
      hs hl hM (pos k) (cap _ hk) (filter_pos M a hM (normalized_pos c θ) k)
      (err k hk) (velocity_le c θ k M (pos k) (cap _ hk))
      (velocity_sq c θ k (pos k)) (descent k hk)
  have energy := filtered_descent a z L N M s ℓ floor hM hs hl safe rfl
    (fun k _ => filter_rec M a hM k) inc lower
  refine (drift_by_normalized h c N M hM hb c0 hc cap).trans ?_
  calc
    _ ≤ 6*‖A‖*M^2 * (2*s*(L 0-floor)) :=
      mul_le_mul_of_nonneg_left energy (by positivity)
    _ = _ := by ring

end
end Schedule

namespace Schedule
noncomputable section
open scoped RealInnerProductSpace
open ViscosityML Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : E →L[ℝ] E} {β : ℕ → ℝ} {s : ℝ} {θ y g : ℕ → E}

/-- Mass of the first n multipliers. Index 0 represents the initial state. -/
def mass (c : ℕ → ℝ) (n : ℕ) := ∑ k ∈ range n, c (k+1)

lemma mass_succ (c : ℕ → ℝ) (n : ℕ) : mass c (n+1) = mass c n + c (n+1) :=
  sum_range_succ _ _

lemma mass_mono (c : ℕ → ℝ) (hp : ∀ k, 1 ≤ c (k+1)) {m n : ℕ} (hm : m ≤ n) :
    mass c m ≤ mass c n := by
  refine sum_le_sum_of_subset_of_nonneg (range_mono hm) ?_
  exact fun k _ _ => zero_le_one.trans (hp k)

lemma y_eq (h : NAG A β s θ y g) (k : ℕ) : y k = θ k + β k • velocity θ k := by
  cases k with
  | zero => simp [velocity, h.extrap0]
  | succ k => exact h.extrap k

omit [InnerProductSpace ℝ E] in
lemma orbit_eq (θ : ℕ → E) (k : ℕ) : θ (k+1) - θ 0 = θ k - θ 0 + velocity θ (k+1) := by
  rw [velocity]
  abel

/-- A simultaneous induction establishes the ball condition before using a
    gradient bound. This avoids requiring global smoothness or a bounded orbit. -/
theorem orbit_control (h : NAG A β s θ y g) (c : ℕ → ℝ) (N : ℕ) (G H ρ : ℝ)
    (hs : 0 < s) (hG : 0 < G) (hH : 0 ≤ H)
    (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1) (c0 : c 0 = 0)
    (hc : ∀ k, c (k+1) = 1 + β k*c k)
    (budget : s*G*mass c N ≤ ρ)
    (ball : ∀ k < N, ‖y k-θ 0‖ ≤ ρ →
        ‖g k‖ ≤ G ∧ ‖g k-g 0‖ ≤ H*‖y k-θ 0‖) :
    let ε := H*(s*G*mass c N)
    (∀ k ≤ N, ‖velocity θ k‖ ≤ s*G*c k ∧
      ‖velocity θ k + (s*c k) • g 0‖ ≤ s*c k*ε ∧
      ‖θ k-θ 0‖ ≤ s*G*mass c k ∧
      ‖θ k-θ 0 + (s*mass c k) • g 0‖ ≤ s*mass c k*ε) ∧
    (∀ k < N, ‖g k‖ ≤ G ∧ ‖g k-g 0‖ ≤ ε) := by
  let ε := H*(s*G*mass c N)
  have pos := coeff_pos β c hb c0 hc
  have grad (k : ℕ) (hk : k < N)
      (hv : ‖velocity θ k‖ ≤ s*G*c k) (hx : ‖θ k-θ 0‖ ≤ s*G*mass c k) :
      ‖g k‖ ≤ G ∧ ‖g k-g 0‖ ≤ ε := by
    have hdist : ‖y k-θ 0‖ ≤ s*G*mass c N := by
      rw [y_eq h, add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (hb k).1]
      have hm := mass_mono c pos (show k+1 ≤ N from hk)
      rw [mass_succ, hc] at hm
      linarith only [mul_le_mul_of_nonneg_left hm (mul_pos hs hG).le,
        mul_le_mul_of_nonneg_left hv (hb k).1, hx, mul_pos hs hG]
    obtain ⟨a,b⟩ := ball k hk (hdist.trans budget)
    exact ⟨a,b.trans (mul_le_mul_of_nonneg_left hdist hH)⟩
  have estimates (k : ℕ) (hk : k ≤ N) :
      ‖velocity θ k‖ ≤ s*G*c k ∧
      ‖velocity θ k + (s*c k) • g 0‖ ≤ s*c k*ε ∧
      ‖θ k-θ 0‖ ≤ s*G*mass c k ∧
      ‖θ k-θ 0 + (s*mass c k) • g 0‖ ≤ s*mass c k*ε := by
    induction k with
    | zero => simp [velocity, mass, c0]
    | succ k ih =>
      have hk' : k < N := hk
      obtain ⟨hv,hr,hx,he⟩ := ih hk'.le
      obtain ⟨hg,hg'⟩ := grad k hk' hv hx
      have v : ‖velocity θ (k+1)‖ ≤ s*G*c (k+1) := by
        rw [velocity_rec h, hc]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hb k).1, Real.norm_of_nonneg hs.le]
        linarith only [mul_le_mul_of_nonneg_left hv (hb k).1, mul_le_mul_of_nonneg_left hg hs.le]
      have r : ‖velocity θ (k+1) + (s*c (k+1)) • g 0‖ ≤ s*c (k+1)*ε := by
        have id : velocity θ (k+1) + (s*c (k+1)) • g 0 =
            β k • (velocity θ k + (s*c k) • g 0) - s • (g k - g 0) := by
          rw [velocity_rec h, hc]
          module
        rw [id, hc]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hb k).1, Real.norm_of_nonneg hs.le]
        linarith only [mul_le_mul_of_nonneg_left hr (hb k).1, mul_le_mul_of_nonneg_left hg' hs.le]
      refine ⟨v,r,?_,?_⟩
      · rw [orbit_eq, mass_succ]
        exact (norm_add_le _ _).trans (by rw [mul_add]; exact add_le_add hx v)
      · have id : θ (k+1)-θ 0 + (s*mass c (k+1)) • g 0 =
            θ k-θ 0 + (s*mass c k) • g 0 + (velocity θ (k+1) + (s*c (k+1)) • g 0) := by
          rw [orbit_eq, mass_succ]
          module
        rw [id, mass_succ]
        exact (norm_add_le _ _).trans (by linarith only [he,r])
  refine ⟨estimates, ?_⟩
  intro k hk
  exact grad k hk (estimates k hk.le).1 (estimates k hk.le).2.2.1

end
end Schedule

namespace Schedule
noncomputable section
open scoped RealInnerProductSpace
open ViscosityML Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : E →L[ℝ] E} {β : ℕ → ℝ} {s : ℝ} {θ y g : ℕ → E}

lemma scaled_quad (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (v w : E) (t G ε : ℝ)
    (ht : 0 ≤ t) (he : 0 ≤ ε)
    (hv : ‖v‖ ≤ t*G) (hw : ‖w‖ ≤ G) (err : ‖v-t • w‖ ≤ t*ε) :
    |Q A v - t^2 * Q A w| ≤ t^2 * (2*‖A‖*G*ε) := by
  have id : Q A v - Q A (t • w) = ⟪v-t • w, A (v+t • w)⟫ := by
    have symm : ⟪v, A (t • w)⟫ = ⟪t • w, A v⟫ := by rw [← hA, real_inner_comm]
    simp only [Q, map_add, inner_sub_left, inner_add_right, symm]
    ring
  have hplus : ‖v+t • w‖ ≤ 2*t*G := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ht]
    linarith only [hv, mul_le_mul_of_nonneg_left hw ht]
  rw [← Q_smul, id]
  calc
    _ ≤ ‖v-t • w‖ * ‖A (v+t • w)‖ := abs_real_inner_le_norm _ _
    _ ≤ (t*ε) * (‖A‖ * (2*t*G)) := by
      exact mul_le_mul err ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hplus
        (norm_nonneg A))) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma mass_nonneg (c : ℕ → ℝ) (hp : ∀ k, 1 ≤ c (k+1)) (N : ℕ) : 0 ≤ mass c N :=
  sum_nonneg fun k _ => zero_le_one.trans (hp k)

lemma signed_step (h : NAG A β s θ y g) (k : ℕ) (c R : ℕ → ℝ)
    (hb : 0 ≤ β k) (hs : 0 < s) (hp : 0 ≤ c k)
    (recR : R (k+1) = β k * R k + 1 + β k * (1+β k)*(c k)^2)
    (G ε : ℝ) (he : 0 ≤ ε)
    (bound : ‖g 0‖ ≤ G) (bg : ‖g k‖ ≤ G) (eg : ‖g k-g 0‖ ≤ ε)
    (bv : ‖velocity θ k‖ ≤ s*G*c k)
    (ev : ‖velocity θ k + (s*c k) • g 0‖ ≤ s*c k*ε)
    (prev : |previousD A θ k - s^2*R k*Q A (g 0)| ≤ s^2*R k*(2*‖A‖*G*ε)) :
    |previousD A θ (k+1) - s^2*R (k+1)*Q A (g 0)| ≤
      s^2*R (k+1)*(2*‖A‖*G*ε) := by
  have gv := scaled_quad h.symm (velocity θ k) (-(g 0)) (s*c k) G ε
    (mul_nonneg hs.le hp) he (by linarith only [bv]) (by simpa using bound)
    (by simpa using ev)
  have qneg : Q A (-(g 0)) = Q A (g 0) := by simp [Q]
  rw [qneg] at gv
  have gg := scaled_quad h.symm (s • g k) (g 0) s G ε hs.le he
    (by rw [norm_smul, Real.norm_of_nonneg hs.le]; exact mul_le_mul_of_nonneg_left bg hs.le)
    bound (by rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
              exact mul_le_mul_of_nonneg_left eg hs.le)
  have coeff : 0 ≤ β k * (1+β k) := by positivity
  rw [previousD, drift_step h, recR]
  rw [abs_le] at prev gv gg ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left prev.1 hb,
      mul_le_mul_of_nonneg_left gv.1 coeff, gg.1]
  · linarith only [mul_le_mul_of_nonneg_left prev.2 hb,
      mul_le_mul_of_nonneg_left gv.2 coeff, gg.2]

/-- Local signed drift and displacement. The assumptions on the ball need
    only be stated at those extrapolated points that lie in the ball.
    The induction establishes that they all lie there up to the horizon. -/
theorem local_signed (h : NAG A β s θ y g) (c R : ℕ → ℝ)
    (N : ℕ) (G H ρ : ℝ) (hN : 1 ≤ N)
    (hs : 0 < s) (hG : 0 < G) (hH : 0 ≤ H)
    (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1) (c0 : c 0 = 0) (R0 : R 0 = 0)
    (hc : ∀ k, c (k+1) = 1 + β k*c k)
    (hr : ∀ k, R (k+1) = β k * R k + 1 + β k * (1+β k)*(c k)^2)
    (budget : s*G*mass c N ≤ ρ)
    (ball : ∀ k < N, ‖y k-θ 0‖ ≤ ρ →
        ‖g k‖ ≤ G ∧ ‖g k-g 0‖ ≤ H*‖y k-θ 0‖) :
    ‖θ N-θ 0 + (s*mass c N) • g 0‖ ≤ H*G*(s*mass c N)^2 ∧
    |Q A (θ N)-Q A (θ 0)-s^2*mass R N*Q A (g 0)| ≤
      (2*‖A‖*H*G^2)*s^3*mass c N*mass R N := by
  let ε := H*(s*G*mass c N)
  obtain ⟨traj,grad⟩ := orbit_control h c N G H ρ hs hG hH hb c0 hc budget ball
  constructor
  · refine (traj N le_rfl).2.2.2.trans (le_of_eq ?_)
    ring
  have pos := coeff_pos β c hb c0 hc
  have hp : ∀ k, 0 ≤ c k := by
    intro k
    cases k with
    | zero => rw [c0]
    | succ k => exact zero_le_one.trans (pos k)
  have he : 0 ≤ ε :=
    mul_nonneg hH (mul_nonneg (mul_pos hs hG).le (mass_nonneg c pos N))
  have bd (k : ℕ) (hk : k ≤ N) :
      |previousD A θ k - s^2*R k*Q A (g 0)| ≤ s^2*R k*(2*‖A‖*G*ε) := by
    induction k with
    | zero => simp [previousD, R0]
    | succ k ih =>
      have hk' : k < N := hk
      exact signed_step h k c R (hb k).1 hs (hp k) (hr k) G ε he
        (grad 0 hN).1 (grad k hk').1 (grad k hk').2
        (traj k hk'.le).1 (traj k hk'.le).2.1 (ih hk'.le)
  have err : |∑ k ∈ range N, (Dnag A θ k - s^2*R (k+1)*Q A (g 0))| ≤
      ∑ k ∈ range N, (s^2*R (k+1)*(2*‖A‖*G*ε)) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro k hk
    simpa only [previousD] using bd (k+1) (mem_range.mp hk)
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, ← sum_mul, ← mul_sum] at err
  rw [drift_nag_sum]
  refine err.trans (le_of_eq ?_)
  dsimp [ε,mass]
  ring

end
end Schedule

namespace Schedule
noncomputable section
open scoped RealInnerProductSpace
open ViscosityML Finset

lemma signed_sandwich (D X κ r : ℝ) (hx : 0 < X) (hr : r < |κ|)
    (e : |D-X*κ| ≤ X*r) :
    0 < D*κ ∧ (|κ|-r)*X ≤ |D| ∧ |D| ≤ (|κ|+r)*X := by
  have hlt : |D-X*κ| < |X*κ| := by
    rw [abs_mul, abs_of_pos hx]
    exact e.trans_lt (mul_lt_mul_of_pos_left hr hx)
  have xnz := abs_pos.mp ((abs_nonneg _).trans_lt hlt)
  constructor
  · rcases lt_or_gt_of_ne xnz with neg | pos
    · have hκ : κ < 0 := neg_of_mul_neg_right neg hx.le
      rw [abs_of_neg neg, abs_lt] at hlt
      exact mul_pos_of_neg_of_neg (by linarith only [hlt.2]) hκ
    · have hκ : 0 < κ := pos_of_mul_pos_right pos hx.le
      rw [abs_of_pos pos, abs_lt] at hlt
      exact mul_pos (by linarith only [hlt.1]) hκ
  · have t := abs_abs_sub_abs_le D (X*κ)
    rw [abs_mul, abs_of_pos hx] at t
    have h := abs_le.mp (t.trans e)
    constructor <;> linarith only [h.1,h.2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : E →L[ℝ] E} {β : ℕ → ℝ} {s : ℝ} {θ y g : ℕ → E}

/-- Signed finite two-sided peak and cubic estimates on a stopped trajectory.
    M is the attained peak and d is the displacement budget. No smoothness
    is needed outside the ball. -/
theorem matched_rate (h : NAG A β s θ y g) (c R : ℕ → ℝ)
    (N : ℕ) (M G H ρ d : ℝ) (hN : 1 ≤ N)
    (hs : 0 < s) (hG : 0 < G) (hH : 0 ≤ H)
    (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1) (c0 : c 0 = 0) (R0 : R 0 = 0)
    (hc : ∀ k, c (k+1) = 1 + β k*c k)
    (hr : ∀ k, R (k+1) = β k * R k + 1 + β k * (1+β k)*(c k)^2)
    (cap : ∀ k ≤ N, c k ≤ M) (att : ∃ k ≤ N, c k = M)
    (safe : G*d ≤ ρ) (small : (2*‖A‖*H*G^2)*d < |Q A (g 0)|)
    (under : s*mass c N ≤ d) (nextStep : d < s*mass c (N+1))
    (ball : ∀ k < N, ‖y k-θ 0‖ ≤ ρ →
        ‖g k‖ ≤ G ∧ ‖g k-g 0‖ ≤ H*‖y k-θ 0‖) :
    let D := Q A (θ N)-Q A (θ 0)
    let κ := Q A (g 0)
    let K := 2*‖A‖*H*G^2
    let T := s^2*(∑ k ∈ range N, (c (k+1))^3)
    0 < D*κ ∧
      (|κ|-K*d)*(s*M^2)^2/6 ≤ |D| ∧ |D| ≤ 3*d*(|κ|+K*d)*(s*M^2) ∧
      (23/48 : ℝ)*(|κ|-K*d)*T ≤ |D| ∧ |D| ≤ 6*(|κ|+K*d)*T := by
  let K := 2*‖A‖*H*G^2
  have hk : 0 ≤ K := by unfold K; positivity
  have hm := mass_nonneg c (coeff_pos β c hb c0 hc) N
  have hd : 0 ≤ d := (mul_nonneg hs.le hm).trans under
  have hg : s*G*mass c N ≤ ρ := by
    linarith only [safe, mul_le_mul_of_nonneg_left under hG.le]
  have bound := (local_signed h c R N G H ρ hN hs hG hH hb c0 R0 hc hr hg ball).2
  have peak := stopped_peak β c R N M s d hb c0 R0 hc hr cap att hN hs under nextStep
  have hM : 0 < M := by
    have h1 : 1 ≤ c 1 := coeff_pos β c hb c0 hc 0
    exact zero_lt_one.trans_le (h1.trans (cap 1 hN))
  have X : 0 < s^2*mass R N := lt_of_lt_of_le (by positivity) peak.2.2.1
  have err : |Q A (θ N)-Q A (θ 0)-s^2*mass R N*Q A (g 0)| ≤ s^2*mass R N*(K*d) := by
    refine bound.trans ?_
    have less := mul_le_mul_of_nonneg_left under (mul_nonneg X.le hk)
    unfold K at *
    linarith only [less]
  obtain ⟨sign,lo,hi⟩ := signed_sandwich _ _ _ _ X small err
  have left : 0 ≤ |Q A (g 0)|-K*d := sub_nonneg.mpr small.le
  have right : 0 ≤ |Q A (g 0)|+K*d := add_nonneg (abs_nonneg _) (mul_nonneg hk hd)
  have cubeLo := (cubic_bounds β c R N hb c0 R0 hc hr).1
  have cubeHi := cubic_upper β c R N hb c0 R0 hc hr
  refine ⟨sign,?_,?_,?_,?_⟩
  · exact le_trans (by rw [mul_div_assoc]; exact
      mul_le_mul_of_nonneg_left peak.2.2.1 left) lo
  · refine hi.trans ?_
    have h' := mul_le_mul_of_nonneg_left peak.2.2.2 right
    unfold K at h'
    dsimp [mass]
    linarith only [h']
  · refine le_trans ?_ lo
    have h' := mul_le_mul_of_nonneg_left cubeLo (mul_nonneg left (sq_nonneg s))
    unfold K at h'
    dsimp [mass]
    linarith only [h']
  · refine hi.trans ?_
    have h' := mul_le_mul_of_nonneg_left cubeHi (mul_nonneg right (sq_nonneg s))
    unfold K at h'
    dsimp [mass]
    linarith only [h']

end
end Schedule

namespace Schedule
open Filter Topology

/-- The limit argument needs only a two-sided envelope, eventually along
    any filter. Apply with μ = sqrt(s) M. The second equivalence records
    eventual separation from zero without a boundedness assumption. -/
theorem peak_limit {ι : Type*} (l : Filter ι) (D μ : ι → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ᶠ i in l, 0 ≤ μ i)
    (lo : ∀ᶠ i in l, a*(μ i)^4 ≤ |D i|)
    (hi : ∀ᶠ i in l, |D i| ≤ b*(μ i)^2) :
    (Tendsto (fun i => |D i|) l (𝓝 0) ↔ Tendsto μ l (𝓝 0)) ∧
    ((∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, δ ≤ |D i|) ↔
      ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in l, t ≤ μ i) := by
  have root : ∀ᶠ i in l, μ i ≤ Real.sqrt (Real.sqrt (|D i| / a)) := by
    filter_upwards [lo] with i hlo
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ ha]
    linarith only [hlo]
  have other : ∀ᶠ i in l, Real.sqrt (|D i|/b) ≤ μ i := by
    filter_upwards [hp, hi] with i hpos hhi
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hpos,(div_le_iff₀ hb).mpr (by linarith only [hhi])⟩
  constructor
  · constructor
    · intro h
      have ht := ((h.div_const a).sqrt).sqrt
      simp only [zero_div, Real.sqrt_zero] at ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht hp root
    · intro h
      have ht := (h.pow 2).const_mul b
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun i => abs_nonneg (D i)) hi
  · constructor
    · rintro ⟨δ,hδ,h⟩
      refine ⟨Real.sqrt (δ/b), Real.sqrt_pos.2 (div_pos hδ hb), ?_⟩
      filter_upwards [other,h] with i h1 h2
      exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h2 hb.le)).trans h1
    · rintro ⟨t,ht,h⟩
      refine ⟨a*t^4, by positivity, ?_⟩
      filter_upwards [lo,h] with i h1 h2
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h2 4) ha.le).trans h1

end Schedule

#print axioms Schedule.forward_peak
#print axioms Schedule.filtered_descent
#print axioms Schedule.uniform_drift
#print axioms Schedule.orbit_control
#print axioms Schedule.local_signed
#print axioms Schedule.matched_rate
#print axioms Schedule.peak_limit
