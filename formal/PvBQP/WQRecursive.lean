import PvBQP.WQPacking

/-! M2. Recursive approximation on padded equal-size fibers.
The old coordinates fixed by a restriction are kept as dummy coordinates.
A permutation swaps them with the index of the fiber, so every entry of
the parent table is represented the same number of times. -/
namespace PvBQP.WQRecursive
open Finset

variable {S W : Type} [Fintype W]

noncomputable def mean {X : Type} [Fintype X] (f : X → ℂ) : ℂ :=
  (∑ x, f x) / Fintype.card X

theorem mean_error (n : ℕ) (f g : Fin (2^n) → ℂ)
    (ε : ℝ) (close : ∀ j, ‖f j - g j‖ ≤ ε) :
    ‖mean f - mean g‖ ≤ ε := by
  have pos : (0 : ℝ) < Fintype.card (Fin (2^n)) := by rw [Fintype.card_fin]; positivity
  unfold mean
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ pos]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin (2^n), ε := sum_le_sum fun j _ => close j
    _ = _ := by simp [mul_comm]

theorem partition (n : ℕ) (f : W → ℂ) (g : Fin (2^n) → W → ℂ) (c : ℂ)
    (σ : Fin (2^n) × W ≃ Fin (2^n) × W)
    (rel : ∀ j w, f (σ (j,w)).2 = c * g j w) :
    mean f = c * mean (fun j => mean (g j)) := by
  have h := Equiv.sum_comp σ (fun p => f p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [rel, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
  have nz : (Fintype.card (Fin (2^n)) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ (by norm_num)
  unfold mean
  rw [← sum_div, ← mul_div_assoc, ← mul_div_assoc, eq_div_iff nz]
  rw [div_mul_eq_mul_div, h, mul_comm]

/-- The supplied data describe one further observation at a node,
without a bound on the value of the sum itself. -/
inductive Packed [AddCommGroup W] (f : W → ℂ) (n r : ℕ) (η : ℝ) : Prop
  | certify {R : Fin n → Type} [∀ i, AddCommGroup (R i)] [∀ i, Fintype (R i)]
      (L : W →+ (∀ i, R i)) (onto : Function.Surjective L)
      (g : ∀ i, R i → ℝ) (major : ∀ w, ‖f w‖ ≤ ∏ i, g i (L w i))
      (size : ∀ i, Fintype.card (R i) ≤ 2^r)
      (small : ∀ i, ∃ z, g i z ≤ 1-η) (unit : ∀ i z, g i z ≤ 1)
      (nonneg : ∀ i z, 0 ≤ g i z)

theorem decays [AddCommGroup W] (f : W → ℂ) (n r : ℕ) (η : ℝ) (pos : 0 ≤ η)
    (pack : Packed f n r η) : ‖mean f‖ ≤ (1-η/2^r)^n := by
  cases pack with
  | certify L onto g major size small unit nonneg =>
    have h := WQPacking.attenuation L onto f g major η r pos size small unit nonneg
    rw [mean, norm_div, Complex.norm_natCast]
    rwa [Fintype.card_fin] at h

theorem drop (u : ℝ) (n q : ℕ) (upper : u ≤ 1) (large : (q : ℝ) ≤ n*u) :
    (1-u)^n ≤ ((2 : ℝ)^q)⁻¹ := by
  have exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have e : 1-u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  calc
    _ ≤ Real.exp (-u) ^ n := pow_le_pow_left₀ (by linarith) e _
    _ = Real.exp ((n : ℝ) * -u) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(q : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 1 ^ q)⁻¹ := by rw [Real.exp_neg, ← Real.exp_nat_mul, mul_one]
    _ ≤ _ := by
      simpa only [one_div] using one_div_le_one_div_of_le
        (show 0 < (2 : ℝ)^q by positivity) (pow_le_pow_left₀ (by norm_num) exp q)

structure Plan (S W : Type) where
  table : ℕ → S → W → ℂ
  count : ℕ → S → ℕ
  width : ℕ → S → ℕ
  child : ∀ r s, Fin (2 ^ width r s) → S
  scale : ℕ → S → ℂ

/-- The level in a plan bounds the remaining rank. The count and width
at r are for the transition from level r+1 to level r. -/
noncomputable def eval (P : Plan S W) (cut : ℕ → ℕ) : ℕ → S → ℂ
  | 0, s => mean (P.table 0 s)
  | r+1, s =>
      if cut (r+1) ≤ P.count r s then 0
      else P.scale r s * mean (fun j => eval P cut r (P.child r s j))

structure Valid [AddCommGroup W] (P : Plan S W) (cut : ℕ → ℕ) (η : ℝ) : Prop where
  pack : ∀ r s, cut (r+1) ≤ P.count r s →
    Packed (P.table (r+1) s) (P.count r s) (r+1) η
  width : ∀ r s, P.count r s < cut (r+1) → P.width r s ≤ (r+1) * P.count r s
  scale : ∀ r s, P.count r s < cut (r+1) → ‖P.scale r s‖ ≤ 1
  fibers : ∀ r s, P.count r s < cut (r+1) →
    ∃ σ : Fin (2^P.width r s) × W ≃ Fin (2^P.width r s) × W,
      ∀ j w, P.table (r+1) s (σ (j,w)).2 = P.scale r s * P.table r (P.child r s j) w

variable [AddCommGroup W]

theorem normalized (P : Plan S W) (cut : ℕ → ℕ) (η : ℝ) (q : ℕ)
    (pos : 0 ≤ η) (unit : η ≤ 1) (valid : Valid P cut η)
    (threshold : ∀ i, (q : ℝ) * 2^i ≤ cut i * η) (k : ℕ) (s : S) :
    ‖mean (P.table k s) - eval P cut k s‖ ≤ ((2 : ℝ)^q)⁻¹ := by
  induction k generalizing s with
  | zero => rw [eval, sub_self, norm_zero]; positivity
  | succ r ih =>
    rw [eval]
    split_ifs with large
    · rw [sub_zero]
      apply (decays _ _ _ η pos (valid.pack r s large)).trans
      apply drop
      · apply (div_le_one (by positivity)).mpr
        exact unit.trans (one_le_pow₀ (by norm_num))
      · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        exact (threshold _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast large) pos)
    · have lt := Nat.lt_of_not_ge large
      obtain ⟨σ,rel⟩ := valid.fibers r s lt
      rw [partition (P.width r s) _ (fun j => P.table r (P.child r s j)) _ σ rel,
        ← mul_sub, norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (valid.scale r s lt)).trans
      exact mean_error _ _ _ _ (fun j => ih (P.child r s j))

theorem rescale (a x y : ℂ) (e p : ℕ) (cap : ‖a‖ ≤ 2^e)
    (err : ‖x-y‖ ≤ ((2 : ℝ)^(e+p))⁻¹) :
    ‖a*x - a*y‖ ≤ ((2 : ℝ)^p)⁻¹ := by
  rw [← mul_sub, norm_mul]
  apply (mul_le_mul cap err (norm_nonneg _) (by positivity)).trans
  rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

def visits (P : Plan S W) (cut : ℕ → ℕ) : ℕ → S → ℕ
  | 0, _ => 1
  | r+1, s =>
      if cut (r+1) ≤ P.count r s then 1
      else 1 + ∑ j, visits P cut r (P.child r s j)

def exponent (cut : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => (r+1)*cut (r+1) + exponent cut r

omit [Fintype W] in
theorem visit_bound (P : Plan S W) (cut : ℕ → ℕ) (η : ℝ)
    (valid : Valid P cut η) (k : ℕ) (s : S) :
    visits P cut k s ≤ (k+1) * 2^(exponent cut k) := by
  induction k generalizing s with
  | zero => simp [visits,exponent]
  | succ r ih =>
    rw [visits]
    split_ifs with large
    · exact Nat.succ_le_of_lt (by positivity)
    · have lt := Nat.lt_of_not_ge large
      have w := (valid.width r s lt).trans (Nat.mul_le_mul_left (r+1) lt.le)
      have size : (2 : ℕ)^P.width r s ≤ 2^((r+1)*cut (r+1)) :=
        pow_le_pow_right₀ (by decide) w
      calc
        _ ≤ 1 + ∑ _j : Fin (2^P.width r s), (r+1) * 2^(exponent cut r) :=
          Nat.add_le_add le_rfl (sum_le_sum fun j _ => ih (P.child r s j))
        _ = 1 + 2^P.width r s * ((r+1) * 2^(exponent cut r)) := by simp
        _ ≤ 1 + 2^((r+1)*cut (r+1)) * ((r+1) * 2^(exponent cut r)) := by gcongr
        _ = 1 + (r+1) * 2^(exponent cut (r+1)) := by
          rw [show exponent cut (r+1) = (r+1)*cut (r+1) + exponent cut r from rfl, pow_add]
          ring
        _ ≤ _ := by
          rw [Nat.add_mul (r+1) 1, one_mul]
          have h : 0 < 2^(exponent cut (r+1)) := by positivity
          omega

/-- For a ceiling threshold, one can take C to be the ceiling of
(e+p+1)/η. The geometric series saves a factor of k. -/
theorem geometric (cut : ℕ → ℕ) (C : ℕ) (cap : ∀ i, cut i ≤ 2^i * C) (k : ℕ) :
    exponent cut k ≤ k * 2^(k+1) * C := by
  induction k with
  | zero => simp [exponent]
  | succ k ih =>
    rw [exponent]
    calc
      _ ≤ (k+1)*(2^(k+1)*C) + k * 2^(k+1) * C :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (cap _)) ih
      _ ≤ _ := by rw [pow_succ 2 (k+1)]; nlinarith [Nat.zero_le (2^(k+1)*C)]

noncomputable def stopping (η : ℝ) (q i : ℕ) : ℕ :=
  ⌈((q : ℝ)+1)*2^i/η⌉₊

theorem threshold (η : ℝ) (pos : 0 < η) (q i : ℕ) :
    (q : ℝ)*2^i ≤ stopping η q i * η := by
  unfold stopping
  apply (div_le_iff₀ pos).mp
  apply le_trans _ (Nat.le_ceil (((q : ℝ)+1)*2^i/η))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) pos.le

theorem ceiling_bound (η : ℝ) (q i : ℕ) :
    stopping η q i ≤ 2^i * ⌈((q : ℝ)+1)/η⌉₊ := by
  unfold stopping
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
  exact le_of_eq (by ring)

/-- The paper's ceiling cutoff, absolute error and total recursive calls.
The exact rank-zero sum is left as a finite sum. -/
theorem approximation (P : Plan S W) (η : ℝ) (e p : ℕ) (pos : 0 < η) (unit : η ≤ 1)
    (valid : Valid P (stopping η (e+p)) η) (k : ℕ) (s : S) (a : ℂ)
    (cap : ‖a‖ ≤ 2^e) :
    ‖a * mean (P.table k s) - a * eval P (stopping η (e+p)) k s‖ ≤ ((2 : ℝ)^p)⁻¹ ∧
      visits P (stopping η (e+p)) k s ≤
        (k+1)*2^(k * 2^(k+1) * ⌈(((e+p : ℕ) : ℝ)+1)/η⌉₊) := by
  constructor
  · exact rescale _ _ _ e p cap
      (normalized P _ η (e+p) pos.le unit valid (threshold η pos (e+p)) k s)
  · apply (visit_bound _ _ _ valid k s).trans
    exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide)
      (geometric _ _ (ceiling_bound η (e+p)) k))

#print axioms approximation
end PvBQP.WQRecursive
