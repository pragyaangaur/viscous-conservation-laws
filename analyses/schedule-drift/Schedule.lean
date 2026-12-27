import Mathlib

namespace Schedule
noncomputable def P (x : ℝ) := (x^4 + 2*x^3 + 17*x^2 + 112*x + 60)/192
theorem step (x : ℝ) (hx : 2 ≤ x) :
    P (x+1) - P x = (x-1)/(x+2)*(P x - P (x-1)) +
      (1 + (x-1)/(x+2)*(1+(x-1)/(x+2))*((x+2)/4)^2) := by
  have h : x + 2 ≠ 0 := by linarith
  unfold P
  field_simp
  ring

theorem schedule_polynomial (B : ℕ → ℝ) (one : B 1 = 1) (two : B 2 = 2)
    (recurrence : ∀ n : ℕ, 2 ≤ n →
      B (n+1) - B n = ((n:ℝ)-1)/(n+2)*(B n - B (n-1)) +
      (1 + ((n:ℝ)-1)/(n+2)*(1+((n:ℝ)-1)/(n+2))*(((n:ℝ)+2)/4)^2)) :
    ∀ n : ℕ, 1 ≤ n → B n = P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      norm_num [one, P]
    by_cases h2 : n = 2
    · subst n
      norm_num [two, P]
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    have e := recurrence k (by omega)
    rw [ih k (by omega) (by omega), ih (k-1) (by omega) (by omega),
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at e
    rw [Nat.cast_add, Nat.cast_one]
    have hk : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    linarith only [e, step k hk]
#print axioms schedule_polynomial
end Schedule

namespace Schedule
open Finset
/-- Error propagation in the signed local estimate. Set d = s² κ and e = K s³ C_N.
The vector inequalities that imply the forcing hypothesis are separate. -/
theorem forcing_bound
    (β D R F f : ℕ → ℝ) (d e : ℝ) (N : ℕ)
    (hβ : ∀ n, 0 ≤ β n)
    (hD : D 0 = F 0) (hR : R 0 = f 0)
    (recD : ∀ n, D (n+1) = β (n+1) * D n + F (n+1))
    (recR : ∀ n, R (n+1) = β (n+1) * R n + f (n+1))
    (h : ∀ n < N, |F n - d * f n| ≤ e * f n) :
    |(∑ n ∈ range N, D n) - d * ∑ n ∈ range N, R n| ≤ e * ∑ n ∈ range N, R n := by
  have aux : ∀ n < N, |D n - d * R n| ≤ e * R n := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [hD, hR]
      exact h 0 hn
    | succ n ih =>
      intro hn
      rw [recD, recR]
      have rearr : β (n+1) * D n + F (n+1) - d * (β (n+1) * R n + f (n+1)) =
          β (n+1) * (D n - d * R n) + (F (n+1) - d * f (n+1)) := by ring
      rw [rearr]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (hβ _)]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) (hβ _)) (h _ hn)).trans ?_
      exact le_of_eq (by ring)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => aux i (mem_range.mp hi))
#print axioms forcing_bound
end Schedule

namespace Schedule
open Finset

private lemma cubic_step (b u v : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hu : 0 ≤ u) (hv : u^3 ≤ 3*v) :
    (1+b*u)^3 ≤ 3*(b*v+1+b*(1+b)*u^2) := by
  have h₁ : 0 ≤ b*(1-b)*(1+b)*u^3 := by
    have : 0 ≤ 1-b := by linarith
    positivity
  have h₂ : 0 ≤ b*(1-b)*u^2 := by
    have : 0 ≤ 1-b := by linarith
    positivity
  linarith only [mul_le_mul_of_nonneg_left hv hb, h₁, h₂,
    sq_nonneg (2*b*u-1)]

private lemma fourth_step (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y+1) :
    x^4 ≤ y^4+4*x^3 := by
  have hr : 0 ≤ (x-y)^2*(2*x^2+(x+y)^2) := by positivity
  linarith only [hr, mul_le_mul_of_nonneg_left h (pow_nonneg hx 3)]

/-- Shift the paper's indices by one, so c 0 and R 0 denote the two
initial zeros. Any attained upper bound M gives both sides at once. -/
theorem peak_bounds (β c R : ℕ → ℝ) (N : ℕ) (M : ℝ)
    (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1) (c0 : c 0 = 0) (R0 : R 0 = 0)
    (hc : ∀ k, c (k+1) = 1 + β k * c k)
    (hr : ∀ k, R (k+1) = β k * R k + 1 + β k * (1+β k) * (c k)^2)
    (bound : ∀ k ≤ N, c k ≤ M) (attained : ∃ k ≤ N, c k = M) :
    M^4 ≤ 12 * (∑ k ∈ range N, R (k+1)) ∧
    (∑ k ∈ range N, R (k+1)) ≤ (1+2*M^2) * ∑ k ∈ range N, c (k+1) := by
  have pos : ∀ k, 0 ≤ c k := by
    intro k
    induction k with
    | zero => rw [c0]
    | succ k ih =>
      rw [hc]
      exact add_nonneg zero_le_one (mul_nonneg (hb k).1 ih)
  have cube : ∀ k, (c k)^3 ≤ 3 * R k := by
    intro k
    induction k with
    | zero => simp [c0, R0]
    | succ k ih =>
      rw [hc, hr]
      exact cubic_step _ _ _ (hb k).1 (hb k).2 (pos k) ih
  have lo : ∀ n, (c n)^4 ≤ 12 * ∑ k ∈ range n, R (k+1) := by
    intro n
    induction n with
    | zero => simp [c0]
    | succ n ih =>
      rw [sum_range_succ]
      have inc : c (n+1) ≤ c n + 1 := by
        rw [hc]
        linarith only [mul_le_mul_of_nonneg_right (hb n).2 (pos n)]
      linarith only [ih, fourth_step _ _ (pos _) inc, cube (n+1)]
  have hi : ∀ k ≤ N, R k ≤ (1+2*M^2)*c k := by
    intro k
    induction k with
    | zero => simp [R0, c0]
    | succ k ih =>
      intro h
      have hk : k ≤ N := by omega
      have h1 : β k * (1+β k) ≤ 2 := by
        nlinarith [(hb k).1, (hb k).2]
      have h2 : (c k)^2 ≤ M^2 := by nlinarith [pos k, bound k hk]
      rw [hr, hc]
      linarith only [mul_le_mul_of_nonneg_left (ih hk) (hb k).1,
        mul_le_mul_of_nonneg_right h1 (sq_nonneg (c k)), h2]
  constructor
  · obtain ⟨i, hi', he⟩ := attained
    rw [← he]
    refine (lo i).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine sum_le_sum_of_subset_of_nonneg (range_mono hi') ?_
    intro k _ _
    linarith only [cube (k+1), pow_nonneg (pos (k+1)) 3]
  · rw [Finset.mul_sum]
    exact sum_le_sum fun k hk => hi (k+1) (mem_range.mp hk)
#print axioms peak_bounds
end Schedule

namespace Schedule
open Finset
noncomputable def phi (x : ℝ) := (2*x^3-3*x^2+4*x)/3
noncomputable def ramp (x : ℝ) := (x^4+2*x^2+3*x)/6

theorem excess_identity (b u v : ℝ) :
    b*v+1+b*(1+b)*u^2 - phi (1+b*u) =
      b*(v-phi u)+(2/3)*b*(1-b^2)*u^3 := by
  unfold phi
  ring

private lemma ramp_step (x : ℝ) : ramp (1+x) = ramp x + phi (1+x) := by
  unfold ramp phi
  ring

private lemma ramp_mono (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) : ramp x ≤ ramp y := by
  unfold ramp
  linarith only [pow_le_pow_left₀ hx h 4, pow_le_pow_left₀ hx h 2, h]

/-- Sharp lower bound for a schedule attaining M. The shifted initial
values correspond to c and R at index -1 in the manuscript. -/
theorem sharp_peak (β c R : ℕ → ℝ) (N : ℕ) (M : ℝ)
    (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1) (c0 : c 0 = 0) (R0 : R 0 = 0)
    (hc : ∀ k, c (k+1) = 1 + β k * c k)
    (hr : ∀ k, R (k+1) = β k * R k + 1 + β k * (1+β k) * (c k)^2)
    (attained : ∃ k ≤ N, c k = M) :
    ramp M ≤ ∑ k ∈ range N, R (k+1) := by
  have pos : ∀ k, 0 ≤ c k := by
    intro k
    induction k with
    | zero => rw [c0]
    | succ k ih =>
      rw [hc]
      exact add_nonneg zero_le_one (mul_nonneg (hb k).1 ih)
  have lower : ∀ k, phi (c k) ≤ R k := by
    intro k
    induction k with
    | zero => simp [c0, R0, phi]
    | succ k ih =>
      rw [hr, hc, ← sub_nonneg, excess_identity]
      have h : 0 ≤ 1-(β k)^2 := by nlinarith [(hb k).1, (hb k).2]
      have hp := (hb k).1
      have hu := pos k
      exact add_nonneg (mul_nonneg hp (sub_nonneg.mpr ih)) (by positivity)
  have lo : ∀ n, ramp (c n) ≤ ∑ k ∈ range n, R (k+1) := by
    intro n
    induction n with
    | zero => simp [c0, ramp]
    | succ n ih =>
      rw [sum_range_succ]
      have le : β n * c n ≤ c n := mul_le_of_le_one_left (pos n) (hb n).2
      have h := ramp_mono _ _ (mul_nonneg (hb n).1 (pos n)) le
      have step := ramp_step (β n * c n)
      rw [← hc] at step
      linarith only [h, step, ih, lower (n+1)]
  obtain ⟨i, hi, he⟩ := attained
  rw [← he]
  refine (lo i).trans (sum_le_sum_of_subset_of_nonneg (range_mono hi) ?_)
  intro k _ _
  refine le_trans ?_ (lower (k+1))
  have h : 0 ≤ c (k+1) * (2*(c (k+1)-3/4)^2+23/8) :=
    mul_nonneg (pos _) (by positivity)
  unfold phi
  linarith only [h]
#print axioms sharp_peak
end Schedule
namespace Schedule
open Finset

/-- One-step storage inequality. The old and new multipliers are u and x.
    v and w are the nonnegative square roots of the shifted, rescaled forcing. -/
private lemma storage_step (u x b v w : ℝ) (hu : 0 ≤ u) (hx : 1 ≤ x)
    (hb1 : b ≤ 1) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : x = 1 + b*u) (hs : 6*x*w^2 ≤ 6*(x-1)*v^2 + 2*x^2) :
    6*x*w^2 + 12*x*w^3 ≤ 6*x^3 + 12*u*v^3 := by
  have hx0 : 0 ≤ x := by linarith
  have ha : 0 ≤ x - 1 := sub_nonneg.mpr hx
  have hd : 0 ≤ u - (x-1) := by nlinarith [mul_le_of_le_one_left hu hb1]
  have p : 0 ≤ (x-1)*(w-v)^2*(w+2*v) := by positivity
  have q : 0 ≤ (x+w)*(x-w)^2 := by positivity
  have r : 0 ≤ (u-(x-1))*v^3 := by positivity
  linarith only [mul_le_mul_of_nonneg_right hs hw, p, q, r]

/-- A two-sided sum of cubes bound, valid with arbitrary resets. The upper
    inequality retains the nonnegative correction 2*c^2-c. -/
theorem cubic_bounds (β c R : ℕ → ℝ) (N : ℕ)
    (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1) (c0 : c 0 = 0) (R0 : R 0 = 0)
    (hc : ∀ k, c (k+1) = 1 + β k * c k)
    (hr : ∀ k, R (k+1) = β k * R k + 1 + β k * (1+β k) * (c k)^2) :
    (23/48 : ℝ) * (∑ k ∈ range N, c (k+1)^3) ≤ (∑ k ∈ range N, R (k+1)) ∧
    (∑ k ∈ range N, (R (k+1) + 2*c (k+1)^2 - c (k+1))) ≤
       6 * (∑ k ∈ range N, c (k+1)^3) := by
  have pos : ∀ k, 0 ≤ c k := by
    intro k
    induction k with
    | zero => rw [c0]
    | succ k ih =>
      rw [hc]
      exact add_nonneg zero_le_one (mul_nonneg (hb k).1 ih)
  have lower : ∀ k, phi (c k) ≤ R k := by
    intro k
    induction k with
    | zero => simp [c0, R0, phi]
    | succ k ih =>
      rw [hr, hc, ← sub_nonneg, excess_identity]
      have h : 0 ≤ 1-(β k)^2 := by nlinarith [(hb k).1, (hb k).2]
      have hp := (hb k).1
      have hu := pos k
      exact add_nonneg (mul_nonneg hp (sub_nonneg.mpr ih)) (by positivity)
  have lo (k : ℕ) : 23/48 * c k ^ 3 ≤ R k := by
    apply le_trans _ (lower k)
    unfold phi
    linarith only [mul_nonneg (pos k) (sq_nonneg (3*c k-8))]
  constructor
  · rw [mul_sum]
    exact sum_le_sum fun i _ => lo (i+1)
  let H (k : ℕ) := R k + 2*c k^2 - c k
  have store : ∀ n, ∃ v : ℝ, 0 ≤ v ∧ H n = 6*c n*v^2 ∧
      (∑ k ∈ range n, H (k+1)) + 12*c n*v^3 ≤
      6 * (∑ k ∈ range n, c (k+1)^3) := by
    intro n
    induction n with
    | zero => exact ⟨0, le_rfl, by simp [H,c0,R0], by simp⟩
    | succ n ih =>
      obtain ⟨v,hv,eq,old⟩ := ih
      have hp := (hb n).1
      have hu := pos n
      have hx : 1 ≤ c (n+1) := by rw [hc]; exact le_add_of_nonneg_right (by positivity)
      have hx0 : 0 < c (n+1) := by linarith
      have hH : 0 ≤ H (n+1) := by
        have hR : 0 ≤ R (n+1) := le_trans (by positivity) (lo (n+1))
        unfold H
        nlinarith
      let w := Real.sqrt (H (n+1) / (6*c (n+1)))
      have hw : 0 ≤ w := Real.sqrt_nonneg _
      have he : H (n+1) = 6*c (n+1)*w^2 := by
        unfold w
        rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
      have hs : 6*c (n+1)*w^2 ≤ 6*(c (n+1)-1)*v^2 + 2*c (n+1)^2 := by
        rw [← he]
        unfold H at eq ⊢
        rw [hr,hc]
        have h : 0 ≤ β n * (1-β n) * c n ^ 2 :=
          mul_nonneg (mul_nonneg hp (sub_nonneg.mpr (hb n).2)) (sq_nonneg _)
        linarith only [congrArg (fun z : ℝ => β n*z) eq, h]
      refine ⟨w,hw,he,?_⟩
      rw [sum_range_succ, sum_range_succ, he]
      linarith only [old, storage_step _ _ _ _ _ hu hx (hb n).2 hv hw (hc n) hs]
  obtain ⟨v,hv,_,bound⟩ := store N
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (pos N)) (by positivity))) bound

/-- Unshifted upper inequality for the original scalar drift. -/
theorem cubic_upper (β c R : ℕ → ℝ) (N : ℕ)
    (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1) (c0 : c 0 = 0) (R0 : R 0 = 0)
    (hc : ∀ k, c (k+1) = 1 + β k * c k)
    (hr : ∀ k, R (k+1) = β k * R k + 1 + β k * (1+β k) * (c k)^2) :
    (∑ k ∈ range N, R (k+1)) ≤ 6 * (∑ k ∈ range N, c (k+1)^3) := by
  have pos : ∀ k, 0 ≤ c k := by
    intro k
    induction k with
    | zero => rw [c0]
    | succ k ih =>
      rw [hc]
      exact add_nonneg zero_le_one (mul_nonneg (hb k).1 ih)
  refine le_trans ?_ (cubic_bounds β c R N hb c0 R0 hc hr).2
  refine sum_le_sum fun k _ => ?_
  have h : 1 ≤ c (k+1) := by
    rw [hc]
    exact le_add_of_nonneg_right (mul_nonneg (hb k).1 (pos k))
  nlinarith

#print axioms cubic_upper
#print axioms cubic_bounds
end Schedule

namespace Schedule
open Finset

/-- The finite estimates behind the peak criterion. Index 0 is the initial
state, so c (N+1) is the first unused multiplier. No regularity of β is needed. -/
theorem stopped_peak (β c R : ℕ → ℝ) (N : ℕ) (M s d : ℝ)
    (hb : ∀ k, 0 ≤ β k ∧ β k ≤ 1) (c0 : c 0 = 0) (R0 : R 0 = 0)
    (hc : ∀ k, c (k+1) = 1 + β k * c k)
    (hr : ∀ k, R (k+1) = β k * R k + 1 + β k * (1+β k) * (c k)^2)
    (bound : ∀ k ≤ N, c k ≤ M) (attained : ∃ k ≤ N, c k = M)
    (hN : 1 ≤ N) (hs : 0 < s)
    (under : s * (∑ k ∈ range N, c (k+1)) ≤ d)
    (hnext : d < s * (∑ k ∈ range (N+1), c (k+1))) :
    M^2 ≤ 2 * (∑ k ∈ range N, c (k+1)) ∧
    d - s * (∑ k ∈ range N, c (k+1)) < s + Real.sqrt (2*s*d) ∧
    (s*M^2)^2/6 ≤ s^2 * (∑ k ∈ range N, R (k+1)) ∧
    s^2 * (∑ k ∈ range N, R (k+1)) ≤ 3*d*(s*M^2) := by
  have pos : ∀ k, 0 ≤ c k := by
    intro k
    induction k with
    | zero => rw [c0]
    | succ k ih =>
      rw [hc]
      exact add_nonneg zero_le_one (mul_nonneg (hb k).1 ih)
  have inc (k : ℕ) : c (k+1) ≤ 1 + c k := by
    rw [hc]
    linarith only [mul_le_mul_of_nonneg_right (hb k).2 (pos k)]
  have sq (n : ℕ) : (c n)^2 ≤ 2 * ∑ k ∈ range n, c (k+1) := by
    induction n with
    | zero => simp [c0]
    | succ n ih =>
      rw [sum_range_succ]
      linarith only [ih, sq_nonneg (c (n+1) - c n),
        mul_le_mul_of_nonneg_right (inc n) (pos (n+1))]
  have peak : M^2 ≤ 2 * ∑ k ∈ range N, c (k+1) := by
    obtain ⟨i, hi, he⟩ := attained
    rw [← he]
    refine (sq i).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun k _ _ => pos (k+1)
  have hm : 1 ≤ M := by
    have hone : c 1 = 1 := by simpa [c0] using hc 0
    exact hone ▸ bound 1 hN
  refine ⟨peak, ?_, ?_, ?_⟩
  · have hsM : s*M ≤ Real.sqrt (2*s*d) := by
      apply Real.le_sqrt_of_sq_le
      linarith only [mul_le_mul_of_nonneg_left peak (sq_nonneg s),
        mul_le_mul_of_nonneg_left under hs.le]
    rw [sum_range_succ] at hnext
    linarith only [hnext, hsM, mul_le_mul_of_nonneg_left ((inc N).trans
      (add_le_add_right (bound N le_rfl) 1)) hs.le]
  · have hlo := sharp_peak β c R N M hb c0 R0 hc hr attained
    unfold ramp at hlo
    have h : M^4/6 ≤ ∑ k ∈ range N, R (k+1) := by
      linarith only [hlo, sq_nonneg M, hm]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg s)]
  · have hhi := (peak_bounds β c R N M hb c0 R0 hc hr bound attained).2
    have hd : 0 ≤ d := le_trans (mul_nonneg hs.le
      (sum_nonneg fun k _ => pos (k+1))) under
    have h : 1 + 2*M^2 ≤ 3*M^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hhi (sq_nonneg s),
      mul_le_mul_of_nonneg_left under (show 0 ≤ s*(1+2*M^2) by positivity),
      mul_le_mul_of_nonneg_left h (mul_nonneg hs.le hd)]

#print axioms stopped_peak
end Schedule
