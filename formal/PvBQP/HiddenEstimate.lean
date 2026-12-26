import PvBQP.MixedExtraWalsh

/-! M6. Additive readout. An affine constant on the data space
disappears after centering the signs. The small-bias shortcut below
uses the scalar identity, for either orientation of the sign. -/
namespace PvBQP.HiddenEstimate
open PvBQP.WalshPair Finset
noncomputable section

theorem centered {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (F : X → ℝ) (P : Y → Bool) (s : Bool)
    (h : ∀ x, F x = sign s * sign (P (e x))) :
    ∑ x, sign s * F x = ∑ y, sign (P y) := by
  calc
    _ = ∑ x, sign (P (e x)) := by
      apply sum_congr rfl
      intro x _
      rw [h, ← mul_assoc, ← pow_two, sign_sq, one_mul]
    _ = _ := Equiv.sum_comp e (fun y => sign (P y))

theorem omitted_bias (s : Bool) (β : ℝ) :
    |sign s * (1 + β^2) / (2 * Real.sqrt 2) - sign s / (2 * Real.sqrt 2)| =
      β^2 / (2 * Real.sqrt 2) := by
  have hs : |sign s| = 1 := by cases s <;> norm_num [sign]
  rw [← sub_div, mul_add, mul_one, add_sub_cancel_left, abs_div, abs_mul, hs,
    one_mul, abs_of_nonneg (sq_nonneg β), abs_of_pos (by positivity : 0 < 2 * Real.sqrt 2)]

end
end PvBQP.HiddenEstimate

