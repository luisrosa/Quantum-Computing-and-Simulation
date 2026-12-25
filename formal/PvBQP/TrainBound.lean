import PvBQP.M5

/-!
# M5. The integer stopping rule and the error of the projected train

The count k comes from the exact comparison T ≤ 2^k e. For T > e
one can choose the least such k. The proof uses blocks of 4r steps
and works at the endpoint 4rk, one step before the implementation cap.
-/

namespace PvBQP.M5

/-- A rational estimate for geometric decrease, valid also for n = 0. -/
theorem block_decrease (u : ℝ) (hu : u ≤ 1) (n : ℕ) :
    (1-u)^n * (1 + (n : ℝ)*u) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have rem := mul_nonneg (pow_nonneg (sub_nonneg.mpr hu) n)
      (mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) (sq_nonneg u))
    calc
      _ = (1-u)^n * (1 + (n : ℝ)*u) -
          (1-u)^n * (((n : ℝ)+1) * u^2) := by ring
      _ ≤ _ := (sub_le_self _ rem).trans ih

/-- Each block of length m reduces the active mass by at least half. -/
theorem binary_blocks (m k : ℕ) (hm : 1 ≤ m) :
    (1 - 1/(m : ℝ))^(m*k) * 2^k ≤ (1 : ℝ) := by
  have pos : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one pos
  have small : 1 / (m : ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using pos)
  have one := block_decrease (1 / (m : ℝ)) small m
  rw [← mul_div_assoc, mul_one, div_self hp.ne'] at one
  rw [pow_mul, ← mul_pow]
  have h : (1 - 1 / (m : ℝ)) ^ m * 2 ≤ 1 := by linarith only [one]
  have hn : 0 ≤ (1 - 1 / (m : ℝ)) ^ m * 2 :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr small) _) (by norm_num)
  simpa only [one_pow] using pow_le_pow_left₀ hn h k

/-- T is the squared Frobenius residual. The active-step hypotheses are
the purity lower bound and the mass captured by the selected column. -/
theorem integer_stop (T : ℕ → ℝ) (r k : ℕ) (e : ℝ)
    (hr : 1 ≤ r) (he : 0 < e) (size : T 0 ≤ 2^k * e)
    (stopped : ∀ n, T n ≤ e → T (n+1) ≤ e)
    (active : ∀ n, e < T n → ∃ P : ℝ,
      (T n - e/2)^2 ≤ (r : ℝ)*P ∧ P ≤ (T n - T (n+1)) * T n) :
    T (4*r*k) ≤ e ∧ T (4*r*k+1) ≤ e := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have den : 0 < 4 * (r : ℝ) := by linarith
  have hq : 0 ≤ 1 - 1 / (4 * (r : ℝ)) := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ den).mpr (by linarith)
  have step (n : ℕ) (hn : e < T n) :
      T (n+1) ≤ (1 - 1 / (4 * (r : ℝ))) * T n := by
    obtain ⟨P, pureBound, capture⟩ := active n hn
    have drop := residual_step (T n) e r P (T n - T (n+1)) he hn
      (by linarith) pureBound capture
    rwa [sub_sub_cancel] at drop
  have bound : T (4*r*k) ≤ e := by
    rcases residual_iterate T e _ hq stopped step (4*r*k) with finished | geom
    · exact finished
    have blocks := binary_blocks (4*r) k (by omega)
    push_cast at blocks
    apply (geom.trans (mul_le_mul_of_nonneg_left size (pow_nonneg hq _))).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left he.le blocks
  exact ⟨bound, stopped _ bound⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Each search starts from the original unfolding. Its final projector
is identified by the squared residual on v, measured at the integer cap.
The spectral and column-search inequalities are supplied for active steps. -/
structure CutSearch (v : E) where
  cut : Cut E
  r : ℕ
  k : ℕ
  e : ℝ
  T : ℕ → ℝ
  rank_pos : 1 ≤ r
  tolerance : 0 < e
  size : ‖v‖^2 ≤ 2^k * e
  initial : T 0 = ‖v‖^2
  stopped : ∀ n, T n ≤ e → T (n+1) ≤ e
  active : ∀ n, e < T n → ∃ P : ℝ,
    (T n - e/2)^2 ≤ (r : ℝ)*P ∧ P ≤ (T n - T (n+1)) * T n
  final_residual : ‖v - cut.act v‖^2 = T (4*r*k+1)

theorem cut_budget (v : E) (xs : List (CutSearch v)) :
    cost v (xs.map CutSearch.cut) ≤ (xs.map CutSearch.e).sum := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, cost]
    refine add_le_add ?_ ih
    rw [x.final_residual]
    exact (integer_stop x.T x.r x.k x.e x.rank_pos x.tolerance
      (x.initial.le.trans x.size) x.stopped x.active).2

/-- Squared error, contraction, and loss in squared norm of the descending
product. The cut tolerances can differ, and the cuts need not commute. -/
theorem train_budget (v : E) (xs : List (CutSearch v)) :
    let w := run v (xs.map CutSearch.cut)
    let budget := (xs.map CutSearch.e).sum
    ‖v - w‖^2 ≤ budget ∧ ‖w‖ ≤ ‖v‖ ∧ ‖v‖^2 - ‖w‖^2 ≤ 4*budget := by
  have h := projection_chain v (xs.map CutSearch.cut)
  have b := cut_budget v xs
  exact ⟨h.1.trans b, run_contracts v _, h.2.2.trans
    (mul_le_mul_of_nonneg_left b (by norm_num))⟩

#print axioms binary_blocks
#print axioms integer_stop
#print axioms train_budget
end PvBQP.M5
