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

/-- After Fourier expansion, the error on each character is at most η
(and zero on the constant). Parseval gives the unit mass hypothesis. -/
theorem small_bias {I : Type} [Fintype I] (w d : I → ℝ) (η : ℝ)
    (mass : ∑ i, (w i)^2 = 1) (bound : ∀ i, |d i| ≤ η) :
    |∑ i, (w i)^2 * d i| ≤ η := by
  apply abs_le.mpr
  constructor
  · calc
      -η = ∑ i, (w i)^2 * (-η) := by rw [← sum_mul, mass, one_mul]
      _ ≤ _ := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (abs_le.mp (bound i)).1 (sq_nonneg _)
  · calc
      _ ≤ ∑ i, (w i)^2 * η := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (abs_le.mp (bound i)).2 (sq_nonneg _)
      _ = η := by rw [← sum_mul, mass, one_mul]

end
end PvBQP.HiddenEstimate

