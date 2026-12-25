import PvBQP.WQFourier

/-! M2. A point of modulus one forces nonnegative logarithmic Fourier
mass under any change of the local phases. -/
namespace PvBQP.Gauge
open Finset WQFourier
variable {Z : Type} [AddCommGroup Z] [Fintype Z] {χ : Z → Z → ℂ}

theorem dominates (p : Pairing χ) (g : Z → ℂ) (z : Z) :
    ‖g z‖ ≤ ∑ x, ‖walsh χ g x‖ := by
  have unit (x : Z) : ‖χ x z‖ = 1 := by
    have h := congrArg norm (p.sign x z)
    rw [norm_mul, norm_one] at h
    nlinarith [norm_nonneg (χ x z)]
  calc
    _ = ‖∑ x, χ x z * walsh χ g x‖ := by rw [inversion p]
    _ ≤ ∑ x, ‖χ x z * walsh χ g x‖ := norm_sum_le _ _
    _ = _ := by simp [unit]

theorem barrier {I : Type} [Fintype I] (Z : I → Type)
    [∀ i, AddCommGroup (Z i)] [∀ i, Fintype (Z i)]
    (χ : ∀ i, Z i → Z i → ℂ) (p : ∀ i, Pairing (χ i))
    (g h : ∀ i, Z i → ℂ) (peak : ∀ i, ∃ z, ‖g i z‖ = 1)
    (preserve : ∀ i z, ‖h i z‖ = ‖g i z‖) (n r : ℕ) (rank : r ≤ 3*n) :
    (n:ℝ) ≤ 3*n - (n:ℝ)/2 - (r:ℝ)/2 +
      ∑ i, Real.log (∑ x, ‖walsh (χ i) (h i) x‖) / Real.log 2 := by
  have rn : (r:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast rank
  refine le_add_of_le_of_nonneg (by linarith) (sum_nonneg fun i _ => ?_)
  obtain ⟨z,hz⟩ := peak i
  have one := dominates (p i) (h i) z
  rw [preserve,hz] at one
  exact div_nonneg (Real.log_nonneg one) (Real.log_nonneg (by norm_num))

#print axioms barrier
end PvBQP.Gauge
