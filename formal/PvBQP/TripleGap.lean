import PvBQP.Promise

/-! M7. In incoming arc coordinates the right sign is a product of
triple signs. The left phase can have arbitrary signs. -/
namespace PvBQP.TripleGap
open Finset LocalLabels
noncomputable section
abbrev Word := Bool × Bool × Bool
def phase (y : Word) : ℝ := if y.1 && y.2.1 && y.2.2 then -1 else 1
def bit (u v : Bool) : ℝ := if u && v then -1 else 1
def pair (x y : Word) : ℝ :=
  bit x.1 y.1 * bit x.2.1 y.2.1 * bit x.2.2 y.2.2
def walsh (x : Word) : ℝ := ∑ y, pair x y * phase y

set_option maxHeartbeats 1600000 in
theorem one_triple : ∑ x, |walsh x| = 20 := by
  norm_num [Word, walsh, phase, pair, bit, Fintype.sum_prod_type, Fintype.sum_bool]

variable {V : Type} [Fintype V] [DecidableEq V]
theorem factor (f : V → Word → ℝ) :
    (∑ x : V → Word, ∏ i, f i (x i)) = ∏ i, ∑ y, f i y := by
  classical
  simp only [prod_univ_sum, Fintype.piFinset_univ]

def raw (s : (V → Word) → ℝ) :=
  ∑ x, s x * ∑ y : V → Word, (∏ i, pair (x i) (y i)) * ∏ i, phase (y i)

def overlap (s : (V → Word) → ℝ) :=
  raw s / ((8:ℝ)^Fintype.card V * Real.sqrt ((8:ℝ)^Fintype.card V))

theorem abs_raw (s : (V → Word) → ℝ) (unit : ∀ x, |s x| = 1) :
    |raw s| ≤ 20^Fintype.card V := by
  classical
  have inner (x : V → Word) :
      (∑ y : V → Word, (∏ i, pair (x i) (y i)) * ∏ i, phase (y i)) =
      ∏ i, walsh (x i) := by
    simpa only [walsh, prod_mul_distrib] using factor (fun i y => pair (x i) y * phase y)
  unfold raw
  simp only [inner]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, unit, one_mul, abs_prod]
  rw [factor (fun _ : V => fun x => |walsh x|)]
  simp [one_triple]

theorem fourier_bound (s : (V → Word) → ℝ) (unit : ∀ x, |s x| = 1) :
    overlap s ^ 2 ≤ (25/32 : ℝ)^Fintype.card V := by
  let n := Fintype.card V
  have den : ((8:ℝ)^n * Real.sqrt ((8:ℝ)^n))^2 = 512^n := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n, pow_mul, ← mul_pow]
    norm_num
  have h := pow_le_pow_left₀ (abs_nonneg (raw s)) (abs_raw s unit) 2
  rw [sq_abs, ← pow_mul, mul_comm (Fintype.card V), pow_mul] at h
  rw [overlap, div_pow, den]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  change ((20:ℝ)^2)^n / (512:ℝ)^n ≤ (25/32 : ℝ)^n
  rw [← div_pow]
  norm_num

variable (a b c : V → V)

omit [DecidableEq V] in
/-- Count ordered incidences by ordering the vertices. -/
theorem handshake (simple : ∀ x, a x ≠ x ∧ b x ≠ x ∧ c x ≠ x ∧
    a x ≠ b x ∧ a x ≠ c x ∧ b x ≠ c x)
    (sym : ∀ x y, Near a b c x y → Near a b c y x) :
    ∃ m : ℕ, 3 * Fintype.card V = 2*m := by
  classical
  let e := Fintype.equivFin V
  let edge (x y : V) : ℕ := if Near a b c x y ∧ e x < e y then 1 else 0
  have pair_count (x y : V) : edge x y + edge y x =
      (if a x = y then 1 else 0) + (if b x = y then 1 else 0) +
      (if c x = y then 1 else 0) := by
    obtain ⟨aa,bb,cc,ab,ac,bc⟩ := simple x
    have rev : Near a b c y x ↔ Near a b c x y := ⟨sym y x, sym x y⟩
    have step (adj : Near a b c x y) : edge x y + edge y x = 1 := by
      have diff : e x ≠ e y := by
        intro h
        have same := e.injective h
        subst y
        exact adj.elim aa (fun k => k.elim bb cc)
      rcases lt_or_gt_of_ne diff with h|h
      · simp [edge, adj, h, not_lt.mpr h.le]
      · simp [edge, rev.mpr adj, h, not_lt.mpr h.le]
    by_cases h : Near a b c x y
    · rw [step h]
      rcases h with rfl|rfl|rfl
      · simp [ab.symm, ac.symm]
      · simp [ab, bc.symm]
      · simp [ac, bc]
    · have hr := mt rev.mp h
      have na : a x ≠ y := fun k => h (.inl k)
      have nb : b x ≠ y := fun k => h (.inr (.inl k))
      have nc : c x ≠ y := fun k => h (.inr (.inr k))
      simp [edge, h, hr, na, nb, nc]
  refine ⟨∑ x, ∑ y, edge x y, ?_⟩
  have row (x : V) : (∑ y, (edge x y + edge y x)) = 3 := by
    simp only [pair_count, sum_add_distrib]
    simp
  have cnt : (∑ x, ∑ y, (edge x y + edge y x)) = 3 * Fintype.card V := by
    simp [row, mul_comm]
  rw [← cnt]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y => edge y x), two_mul]

theorem excludes [Nonempty V]
    (simple : ∀ x, a x ≠ x ∧ b x ≠ x ∧ c x ≠ x ∧
      a x ≠ b x ∧ a x ≠ c x ∧ b x ≠ c x)
    (sym : ∀ x y, Near a b c x y → Near a b c y x)
    (p q : V → ℕ) (u : Rule a b c p q) (v : Rule a b c q p) (l : Link a b c p q)
    (s : (V → Word) → ℝ) (unit : ∀ x, |s x| = 1) : |overlap s| < 1/3 := by
  obtain ⟨m, hm⟩ := handshake a b c simple sym
  exact (Promise.misses_gap a b c (fun x => (simple x).2.2.2) sym m hm p q u v l
    (overlap s) (fourier_bound s unit)).2

#print axioms excludes
end
end PvBQP.TripleGap
