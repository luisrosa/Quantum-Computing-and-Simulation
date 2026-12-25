import Mathlib

/-! M5. Finite pair queries, equality tests and support checks. -/
namespace PvBQP.Queries
open Finset
variable {I J X : Type*} [Fintype I] [Fintype J]

theorem pair_query (A : I → X → ℝ) (B : J → X → ℝ) (D : Finset X) :
    (∑ x ∈ D, (∑ i, A i x) * ∑ j, B j x) =
      ∑ i, ∑ j, ∑ x ∈ D, A i x * B j x := by
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem mass_query (A : I → X → ℝ) (D : Finset X) :
    (∑ x ∈ D, (∑ i, A i x)^2) =
      ∑ i, ∑ j, ∑ x ∈ D, A i x * A j x := by
  simp only [pow_two]
  exact pair_query A A D

theorem mass_zero (v : X → ℝ) (D : Finset X) :
    (∑ x ∈ D, v x^2) = 0 ↔ ∀ x ∈ D, v x = 0 := by
  rw [sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (v x))]
  simp

theorem equal_of_norm [Fintype X] (v w : X → ℝ) :
    (∑ x, (v x - w x)^2) = 0 ↔ v = w := by
  rw [mass_zero (fun x => v x - w x)]
  simp [funext_iff, sub_eq_zero]

omit [Fintype I] in
theorem affine_hull_test [Fintype X] (v : X → ℝ)
    (passes : I → X → Prop) [∀ i, DecidablePred (passes i)] :
    (∀ i, (∑ x ∈ univ.filter (fun x => ¬ passes i x), v x^2) = 0) ↔
    (∀ x, v x ≠ 0 → ∀ i, passes i x) := by
  constructor
  · intro check x hx i
    by_contra bad
    exact hx ((mass_zero _ _).mp (check i) x (mem_filter.mpr ⟨mem_univ _,bad⟩))
  · intro support i
    apply (mass_zero _ _).mpr
    intro x hx
    by_contra ne
    exact (mem_filter.mp hx).2 (support x ne i)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem expectation_test (x y : E) (isometry : ‖y‖ = ‖x‖) :
    inner ℝ x y = ‖x‖^2 ↔ x = y := by
  constructor
  · intro h
    have s : ‖x - y‖^2 = 0 := by
      rw [norm_sub_sq_real, isometry, h]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp s))
  · rintro rfl
    exact real_inner_self_eq_norm_sq _

/-- In a joint eigenbasis, a negative eigenvalue of any generator
suffices to charge the full squared coefficient outside the fixed line. -/
theorem approximate_certificate [Fintype X] [DecidableEq X]
    (w : X → ℝ) (pos : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (fixed : X) (sign : I → X → ℝ)
    (unit : ∀ i x, sign i x ≤ 1)
    (detect : ∀ x, x ≠ fixed → ∃ i, sign i x = -1) :
    1 - w fixed ≤ (1/2:ℝ) * ∑ i, (1 - ∑ x, w x * sign i x) := by
  have step (x : X) : 2 * (w x - if x = fixed then w x else 0) ≤
      ∑ i, (w x - w x * sign i x) := by
    have nonneg (i : I) (_ : i ∈ univ) : 0 ≤ w x - w x * sign i x :=
      sub_nonneg.mpr (mul_le_of_le_one_right (pos x) (unit i x))
    by_cases h : x = fixed
    · rw [if_pos h, sub_self, mul_zero]
      exact sum_nonneg nonneg
    · obtain ⟨i,hi⟩ := detect x h
      refine le_trans ?_ (single_le_sum nonneg (mem_univ i))
      rw [hi, if_neg h]
      linarith
  have h := sum_le_sum (s := univ) (fun x _ => step x)
  rw [← mul_sum, sum_sub_distrib, total, sum_comm] at h
  simp only [sum_sub_distrib, total] at h
  have eq : (∑ x, if x = fixed then w x else 0) = w fixed := by simp
  rw [eq] at h
  rw [sum_sub_distrib]
  linarith only [h]

end PvBQP.Queries
