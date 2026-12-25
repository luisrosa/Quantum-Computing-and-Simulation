import Mathlib

/-! M6. The scalar after the shift and the sums over b and c.
Here s(a) is the sign of P(a), and Lᵢ a d is the transform at a+d. -/
namespace PvBQP.M6
open Finset

theorem scalar_identity {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (s : A → ℝ) (v : A) (L₀ L₁ : A → A → ℝ)
    (sign : ∀ a, s a ^ 2 = 1)
    (zero : ∀ a d, L₀ a d = if a = d then (Fintype.card A : ℝ) else 0)
    (flat : ∀ a d, L₁ a d ^ 2 = (Fintype.card A : ℝ)) :
    let N := (Fintype.card A : ℝ)
    s v * (∑ a, ∑ d, s a * s d *
      (L₀ a d ^ 2 - L₀ a d * L₁ a d + L₁ a d * L₀ a d + L₁ a d ^ 2))
      / (N ^ 3 * (2 * Real.sqrt 2)) =
      s v * (1 + ((∑ a, s a) / N) ^ 2) / (2 * Real.sqrt 2) := by
  let N := (Fintype.card A : ℝ)
  have pos : 0 < N := by
    change (0 : ℝ) < (Fintype.card A : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have entry (a d : A) :
      s a * s d * (L₀ a d ^ 2 - L₀ a d * L₁ a d + L₁ a d * L₀ a d + L₁ a d ^ 2) =
      (if a = d then N ^ 2 else 0) + N * (s a * s d) := by
    rw [flat, zero]
    change s a * s d * ((if a = d then N else 0) ^ 2 -
      (if a = d then N else 0) * L₁ a d + L₁ a d * (if a = d then N else 0) + N) = _
    by_cases h : a = d
    · subst d
      simp [← pow_two, sign]
      ring
    · simp only [if_neg h]
      ring
  have diag : (∑ a : A, ∑ d : A, if a = d then N ^ 2 else 0) = N ^ 3 := by
    simp [N]
    ring
  have pairs : (∑ a, ∑ d, N * (s a * s d)) = N * (∑ a, s a) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  dsimp only
  simp only [entry, sum_add_distrib, diag, pairs]
  have nz : N ≠ 0 := pos.ne'
  change s v * (N ^ 3 + N * (∑ a, s a) ^ 2) / (N ^ 3 * (2 * Real.sqrt 2)) =
    s v * (1 + ((∑ a, s a) / N) ^ 2) / (2 * Real.sqrt 2)
  field_simp

/-- Multiplication by the shift sign leaves a positive margin above one third. -/
theorem scalar_margin (σ β Φ : ℝ) (sign : σ ^ 2 = 1)
    (value : Φ = σ * (1 + β ^ 2) / (2 * Real.sqrt 2)) :
    1 / 3 < σ * Φ := by
  rw [value, ← mul_div_assoc, ← mul_assoc, ← pow_two, sign, one_mul]
  apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)
    (by positivity : 0 < 2 * Real.sqrt 2)).mpr
  have h : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_nonneg β]

#print axioms scalar_identity
#print axioms scalar_margin
end PvBQP.M6
