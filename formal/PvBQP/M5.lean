import Mathlib

/-!
# M5. Search, geometric decrease and a chain of projections

A cut comes with an action on the ambient real inner-product space.
Its residual is orthogonal to every output of that action. Complex
Hilbert spaces may be viewed as real inner-product spaces.

The estimates use residuals of the *original* input at every cut.
The list order is the order of application (largest prefix first).
-/

namespace PvBQP.M5

/-- At a binary split, a nondecreasing ratio can be certified by
cross multiplication, including when one address set has zero mass. -/
theorem choose_child (a b u v r : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < a + b)
    (hu : a = 0 → u = 0) (hv : b = 0 → v = 0)
    (hr : r * (a + b) ≤ u + v) :
    (0 < a ∧ r * a ≤ u) ∨ (0 < b ∧ r * b ≤ v) := by
  rw [mul_add] at hr
  rcases ha.eq_or_lt with h | h
  · have e := hu h.symm
    right
    rw [← h, mul_zero, e] at hr
    constructor <;> linarith
  rcases hb.eq_or_lt with k | k
  · have e := hv k.symm
    left
    rw [← k, mul_zero, e] at hr
    constructor <;> linarith
  by_cases c : r * a ≤ u
  · exact Or.inl ⟨h, c⟩
  · exact Or.inr ⟨k, by linarith⟩

/-- The two premises are the singular-value Cauchy bound on purity
and the conditional search guarantee for the removed column. -/
theorem residual_step (T e r P gain : ℝ)
    (he : 0 < e) (ht : e < T) (hr : 0 < r)
    (purity : (T - e / 2)^2 ≤ r * P) (capture : P ≤ gain * T) :
    T - gain ≤ (1 - 1 / (4*r)) * T := by
  have pos : 0 < T := lt_trans he ht
  have mass : T^2 / 4 ≤ r * (gain * T) := by
    apply le_trans _ (le_trans purity (mul_le_mul_of_nonneg_left capture hr.le))
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (show 0 ≤ 3*T-e by linarith)]
  have h : T / (4*r) ≤ gain := by
    apply (div_le_iff₀ (by positivity : 0 < 4*r)).2
    apply le_of_mul_le_mul_right _ pos
    nlinarith
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  linarith

/-- The cap proof needs a geometric residual bound only while the
procedure is active. Once it stops, hold the residual fixed. -/
theorem residual_iterate (T : ℕ → ℝ) (e q : ℝ)
    (hq : 0 ≤ q) (stopped : ∀ n, T n ≤ e → T (n+1) ≤ e)
    (step : ∀ n, e < T n → T (n+1) ≤ q * T n) (n : ℕ) :
    T n ≤ e ∨ T n ≤ q^n * T 0 := by
  induction n with
  | zero => right; simp
  | succ n ih =>
    rcases le_or_gt (T n) e with h | h
    · exact Or.inl (stopped n h)
    right
    have prev := ih.resolve_left (not_le.mpr h)
    rw [pow_succ', mul_assoc]
    exact (step n h).trans (mul_le_mul_of_nonneg_left prev hq)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Cut (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  act : E → E
  orth : ∀ x y, inner ℝ (act x) (y - act y) = 0

theorem discarded (p : Cut E) (x : E) :
    ‖x - p.act x‖^2 = ‖x‖^2 - ‖p.act x‖^2 := by
  have h := p.orth x x
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real, real_inner_comm]
  linarith

def run (x : E) : List (Cut E) → E
  | [] => x
  | p :: ps => run (p.act x) ps

noncomputable def cost (v : E) : List (Cut E) → ℝ
  | [] => 0
  | p :: ps => ‖v - p.act v‖^2 + cost v ps

theorem run_contracts (x : E) (ps : List (Cut E)) : ‖run x ps‖ ≤ ‖x‖ := by
  induction ps generalizing x with
  | nil => exact le_rfl
  | cons p ps ih =>
    apply (ih (p.act x)).trans
    nlinarith [discarded p x, sq_nonneg ‖x - p.act x‖, norm_nonneg x, norm_nonneg (p.act x)]

/-- Weighted sum-of-squares form of the projection-chain estimate.
The starting vector x is allowed to be the result of earlier projections. -/
theorem weighted_chain (v x : E) (ps : List (Cut E)) (t : ℝ) :
    t * (‖v - run x ps‖^2 - ‖v - x‖^2) +
      (t - t^2) * (‖x‖^2 - ‖run x ps‖^2) ≤ cost v ps := by
  induction ps generalizing x with
  | nil => simp [run, cost]
  | cons p ps ih =>
    have h : 2 * inner ℝ (v - p.act v) (x - p.act x) =
        ‖v - p.act x‖^2 - ‖v - x‖^2 + (‖x‖^2 - ‖p.act x‖^2) := by
      rw [inner_sub_left, p.orth, inner_sub_right, norm_sub_sq_real, norm_sub_sq_real]
      ring
    have s := sq_nonneg ‖(v - p.act v) - t • (x - p.act x)‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, discarded p x] at s
    simp only [run, cost]
    linarith only [s, ih (p.act x), congrArg (fun a : ℝ => t*a) h]

/-- Both bounds hold for arbitrary, possibly noncommuting projections. -/
theorem projection_chain (v : E) (ps : List (Cut E)) :
    ‖v - run v ps‖^2 ≤ cost v ps ∧
    0 ≤ ‖v‖^2 - ‖run v ps‖^2 ∧ ‖v‖^2 - ‖run v ps‖^2 ≤ 4 * cost v ps := by
  have a := weighted_chain v v ps 1
  have b := weighted_chain v v ps (1/2)
  rw [sub_self, norm_zero] at a b
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith [run_contracts v ps, norm_nonneg (run v ps)]
  · linarith [sq_nonneg ‖v - run v ps‖]

#print axioms choose_child
#print axioms residual_step
#print axioms residual_iterate
#print axioms discarded
#print axioms run_contracts
#print axioms weighted_chain
#print axioms projection_chain
end PvBQP.M5

namespace PvBQP.M5

/-- Optimizing the weighted estimate also covers zero loss. -/
theorem loss_envelope (d η S : ℝ) (s : 0 ≤ S) (h : 0 ≤ η)
    (all_t : ∀ t : ℝ, t*d + (t - t^2)*η ≤ S) :
    d ≤ 2 * Real.sqrt (S*η) - η ∧
    2 * Real.sqrt (S*η) - η = S - (Real.sqrt η - Real.sqrt S)^2 := by
  have disc : (d+η)^2 ≤ 4 * η * S := by
    by_cases z : η = 0
    · have zd : d = 0 := by
        by_contra ne
        have t := all_t ((S+1)/d)
        rw [z, mul_zero, add_zero, div_mul_cancel₀ _ ne] at t
        linarith
      simp [zd, z]
    · let t := (d+η)/(2*η)
      calc
        _ = 4 * η * (t*d + (t-t^2)*η) := by
          dsimp [t]
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (all_t t) (by positivity)
  constructor
  · have root := Real.sq_sqrt (mul_nonneg s h)
    have nonneg := Real.sqrt_nonneg (S*η)
    by_contra! bad
    have pos : 0 < (d+η-2*Real.sqrt (S*η)) * (d+η+2*Real.sqrt (S*η)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [disc, root, pos]
  · rw [Real.sqrt_mul s]
    nlinarith only [Real.sq_sqrt s, Real.sq_sqrt h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The loss-sensitive bound in the projection-chain lemma. -/
theorem sharp_chain (v : E) (ps : List (Cut E)) :
    let η := ‖v‖^2 - ‖run v ps‖^2
    let S := cost v ps
    ‖v - run v ps‖^2 ≤ 2 * Real.sqrt (S*η) - η ∧
    2 * Real.sqrt (S*η) - η = S - (Real.sqrt η - Real.sqrt S)^2 := by
  have bounds := projection_chain v ps
  refine loss_envelope _ _ _ ((sq_nonneg _).trans bounds.1) bounds.2.1 ?_
  intro t
  simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    using weighted_chain v v ps t

#print axioms loss_envelope
#print axioms sharp_chain
end PvBQP.M5
