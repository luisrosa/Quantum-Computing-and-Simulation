import Mathlib

/-! M2. Two-copy reduction and expansion of the product of column
biases. The row and column phases are unrestricted. -/
namespace PvBQP.WQCut
open Finset

variable {X Y I : Type} [Fintype X] [Fintype Y]

/-- Jensen for a finite law, allowing an additional bounded twist. -/
theorem jensen (p : Y → ℝ) (nonneg : ∀ y, 0 ≤ p y) (total : ∑ y, p y = 1)
    (f v : Y → ℂ) (unit : ∀ y, ‖v y‖ ≤ 1) :
    ‖∑ y, (p y : ℂ) * v y * f y‖^2 ≤ ∑ y, p y * ‖f y‖^2 := by
  let m := ∑ y, p y * ‖f y‖
  have le : ‖∑ y, (p y : ℂ) * v y * f y‖ ≤ m := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro y _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nonneg y)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (nonneg y) (unit y)) (norm_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) le 2).trans
  have h : 0 ≤ ∑ y, p y * (‖f y‖ - m)^2 :=
    sum_nonneg fun y _ => mul_nonneg (nonneg y) (sq_nonneg _)
  have e (y : Y) : p y * (‖f y‖ - m)^2 =
      p y * ‖f y‖^2 - (p y * ‖f y‖) * (2*m) + p y * m^2 := by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, total] at h
  change 0 ≤ (∑ y, p y * ‖f y‖^2) - m * (2*m) + 1 * m^2 at h
  linarith

noncomputable def corr (p : Y → ℝ) (F : X → Y → ℂ) (x z : X) :=
  ∑ y, (p y : ℂ) * F x y * star (F z y)

/-- The modulus of u x is the row probability. -/
theorem two_copies (p : Y → ℝ) (nonneg : ∀ y, 0 ≤ p y) (total : ∑ y, p y = 1)
    (F : X → Y → ℂ) (u : X → ℂ) (v : Y → ℂ) (unit : ∀ y, ‖v y‖ ≤ 1) :
    ‖∑ y, (p y : ℂ) * v y * (∑ x, u x * F x y)‖^2 ≤
      ∑ x, ∑ z, ‖u x‖ * ‖u z‖ * ‖corr p F x z‖ := by
  let f := fun y => ∑ x, u x * F x y
  have expand (y : Y) : ((p y * ‖f y‖^2 : ℝ) : ℂ) =
      ∑ x, ∑ z, u x * star (u z) * ((p y : ℂ) * F x y * star (F z y)) := by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      ← Complex.star_def]
    unfold f
    rw [star_sum, sum_mul, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [star_mul]
    ring
  have eq : (((∑ y, p y * ‖f y‖^2) : ℝ) : ℂ) =
      ∑ x, ∑ z, u x * star (u z) * corr p F x z := by
    rw [Complex.ofReal_sum]
    simp only [expand]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    unfold corr
    rw [← mul_sum]
  apply (jensen p nonneg total f v unit).trans
  have pos : 0 ≤ ∑ y, p y * ‖f y‖^2 :=
    sum_nonneg fun y _ => mul_nonneg (nonneg y) (sq_nonneg _)
  have h := congrArg (fun a : ℂ => ‖a‖) eq
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg pos] at h
  rw [h]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro x _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro z _
  rw [norm_mul, norm_mul, norm_star]

/-- Expansion with a running mass factor B. No independence is assumed
between the events A x i, only bounds on simultaneous intersections. -/
theorem smooth (S : Finset I) (a b ρ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (A : X → I → ℝ) (p : X → ℝ) (B : ℝ)
    (mom : ∀ T ⊆ S, (∑ x, p x * ∏ i ∈ T, A x i) ≤ B * ρ^T.card) :
    (∑ x, p x * ∏ i ∈ S, (a + b * A x i)) ≤ B * (a + b*ρ)^S.card := by
  classical
  induction S using Finset.induction_on generalizing p B with
  | empty => simpa using mom ∅ (Subset.refl _)
  | @insert i S hi ih =>
    have old := ih p B (fun T h => mom T (h.trans (subset_insert _ _)))
    have sub (T : Finset I) (h : T ⊆ S) :
        (∑ x, p x * A x i * ∏ j ∈ T, A x j) ≤ B * ρ * ρ^T.card := by
      have ne : i ∉ T := fun hiT => hi (h hiT)
      have e := mom (insert i T) (insert_subset_insert i h)
      simp only [prod_insert ne, card_insert_of_notMem ne, pow_succ] at e
      simpa only [mul_assoc, mul_left_comm, mul_comm] using e
    have new := ih (fun x => p x * A x i) (B*ρ) sub
    let g := fun x => ∏ j ∈ S, (a + b * A x j)
    have e (x : X) : p x * (∏ j ∈ insert i S, (a + b * A x j)) =
        a * (p x * g x) + b * (p x * A x i * g x) := by
      rw [prod_insert hi]
      unfold g
      ring
    simp only [e, sum_add_distrib, ← mul_sum, card_insert_of_notMem hi]
    apply (add_le_add (mul_le_mul_of_nonneg_left old ha)
      (mul_le_mul_of_nonneg_left new hb)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- Each selected event records whether the corresponding output of the
difference map vanishes. The moment premise expresses the joint fiber
bound of the compatibility lemma on every selected subset. -/
theorem attenuation (p : Y → ℝ) (nonneg : ∀ y, 0 ≤ p y) (total : ∑ y, p y = 1)
    (F : X → Y → ℂ) (u : X → ℂ) (v : Y → ℂ) (unit : ∀ y, ‖v y‖ ≤ 1)
    (S : Finset I) (η ρ : ℝ) (lo : 0 ≤ η) (hi : η ≤ 1/2)
    (A : X × X → I → ℝ)
    (column : ∀ x z, ‖corr p F x z‖ ≤ ∏ i ∈ S, (1-2*η + 2*η*A (x,z) i))
    (joint : ∀ T ⊆ S,
      (∑ w : X × X, ‖u w.1‖ * ‖u w.2‖ * ∏ i ∈ T, A w i) ≤ ρ^T.card) :
    ‖∑ y, (p y : ℂ) * v y * (∑ x, u x * F x y)‖^2 ≤
      (1-2*η + 2*η*ρ)^S.card := by
  have h := smooth S (1-2*η) (2*η) ρ (by linarith) (by linarith) A
    (fun w => ‖u w.1‖ * ‖u w.2‖) 1 (fun T h => by rw [one_mul]; exact joint T h)
  rw [one_mul, Fintype.sum_prod_type] at h
  apply (two_copies p nonneg total F u v unit).trans
  apply le_trans _ h
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro z _
  exact mul_le_mul_of_nonneg_left (column x z) (by positivity)

/-- The local parity probabilities for two independent copies. -/
theorem difference_spread (p η : ℝ) (lower : η ≤ p) (upper : p ≤ 1 - η) :
    2*η*(1-η) ≤ 2*p*(1-p) ∧ 2*η*(1-η) ≤ p^2 + (1-p)^2 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr upper)]
  · nlinarith [sq_nonneg (p-1/2), sq_nonneg (η-1/2)]

/-- For a binary column, nonzero forms are bounded by the imbalance of
the two outcomes. Distinct column blocks can then be multiplied. -/
theorem bias (p η : ℝ) (lower : η ≤ p) (upper : p ≤ 1 - η) :
    |(1-p) - p| ≤ 1-2*η := abs_le.mpr (by constructor <;> linarith)

theorem column_bias (p : Y → ℝ) (total : ∑ y, p y = 1) (F G : Y → ℂ)
    (s : Y → Bool) (signs : ∀ y, F y * star (G y) = if s y then -1 else 1)
    (η : ℝ) (lo : η ≤ ∑ y, if s y then p y else 0)
    (hi : (∑ y, if s y then p y else 0) ≤ 1-η) :
    ‖∑ y, (p y : ℂ) * F y * star (G y)‖ ≤ 1-2*η := by
  let b := fun y => if s y then p y else 0
  have e (y : Y) : (p y : ℂ) * F y * star (G y) = ((p y - b y - b y : ℝ) : ℂ) := by
    rw [mul_assoc, signs]
    unfold b
    split_ifs <;> push_cast <;> ring
  simp only [e, ← Complex.ofReal_sum, sum_sub_distrib, total, Complex.norm_real,
    Real.norm_eq_abs]
  exact bias _ _ lo hi

theorem full_base (η : ℝ) : 1-2*η + 2*η*(1-η) = 1-2*η^2 := by ring

omit [Fintype X] in
/-- The column estimate in attenuation follows block by block from
independence. A bound of one may be used on unselected blocks. -/
theorem product_corr [Fintype I] [DecidableEq I] {Z : I → Type} [∀ i, Fintype (Z i)]
    (p : ∀ i, Z i → ℝ) (F : ∀ i, X → Z i → ℂ)
    (x z : X) (b : I → ℝ) (each : ∀ i, ‖corr (p i) (F i) x z‖ ≤ b i) :
    ‖corr (fun y : ∀ i, Z i => ∏ i, p i (y i))
      (fun u y => ∏ i, F i u (y i)) x z‖ ≤ ∏ i, b i := by
  have eq : corr (fun y : ∀ i, Z i => ∏ i, p i (y i))
      (fun u y => ∏ i, F i u (y i)) x z = ∏ i, corr (p i) (F i) x z := by
    unfold corr
    rw [Fintype.prod_sum (fun i j => (p i j : ℂ) * F i x j * star (F i z j))]
    simp only [prod_mul_distrib, Complex.ofReal_prod, star_prod]
  rw [eq,norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => each i)

/-- Tangent-line bound for the kth power at 1. -/
theorem tangent (ρ : ℝ) (h : 0 ≤ ρ) (k : ℕ) :
    1 + (k : ℝ)*(ρ-1) ≤ ρ^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have s := mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (sq_nonneg (ρ-1))
    nlinarith [mul_le_mul_of_nonneg_right ih h]

theorem exponential (η ρ : ℝ) (k r : ℕ) (hk : 0 < k) (lo : 0 ≤ η) (hi : η ≤ 1/2)
    (pos : 0 ≤ ρ) (root : ρ^k = 1-2*η*(1-η)) :
    (1-2*η + 2*η*ρ)^r ≤ Real.exp (-2*η^2*r/k) := by
  have h := tangent ρ pos k
  rw [root] at h
  have s : (k : ℝ)*(ρ-1) ≤ -η := by nlinarith
  have b : 1-2*η + 2*η*ρ ≤ 1 + (-2*η^2/(k : ℝ)) := by
    rw [add_comm (1 : ℝ), ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left s lo]
  have c : 1-2*η + 2*η*ρ ≤ Real.exp (-2*η^2/k) := by
    apply b.trans
    rw [add_comm]
    exact Real.add_one_le_exp _
  have z : 0 ≤ 1-2*η + 2*η*ρ := by nlinarith
  have p := pow_le_pow_left₀ z c r
  rw [← Real.exp_nat_mul] at p
  rw [show -2*η^2*(r : ℝ)/k = (r : ℝ)*(-2*η^2/k) by ring]
  exact p

#print axioms two_copies
#print axioms attenuation
#print axioms exponential
end PvBQP.WQCut
