import PvBQP.M3
import PvBQP.WQGauss

/-! M3. The finite Parseval argument works for a translated grid because
a column may have an arbitrary constant phase. No integral is required. -/
namespace PvBQP.JetEnergy
open Finset

variable {J K : Type} [AddCommGroup J] [Fintype J] [Fintype K]

/-- A translation can separate two frequencies even on a shifted grid.
Choose a shift t such that shifting the two columns multiplies them by
different unit phases. -/
theorem column_orthogonality (x y : J → ℂ)
    (t : J) (a b : ℂ) (left : ∀ j, x (j+t) = x j * a)
    (right : ∀ j, y (j+t) = y j * b) (unit : ‖b‖ = 1) (ne : a ≠ b) :
    ∑ j, x j * star (y j) = 0 := by
  apply PvBQP.WQGauss.character_sum _ t (a * star b)
  · intro j
    rw [left, right, star_mul]
    ring
  · intro bad
    have e : b * star b = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]
      norm_num
    have nz : star b ≠ 0 := by
      intro zero
      rw [zero, mul_zero] at e
      exact zero_ne_one e
    exact ne (mul_right_cancel₀ nz (bad.trans e.symm))

/-- Distinct frequencies can be identified by their one-step multipliers.
The columns need only satisfy the cyclic recurrence and have unit norms. -/
theorem discrete_parseval (F : J → K → ℂ) (c : K → ℂ) (t : J) (z : K → ℂ)
    (step : ∀ j k, F (j+t) k = F j k * z k)
    (unit : ∀ j k, ‖F j k‖ = 1) (distinct : Function.Injective z) :
    (∑ j, ‖∑ k, F j k * c k‖^2) = (Fintype.card J : ℝ) * ∑ k, ‖c k‖^2 := by
  classical
  let X := fun j k => F j k * c k
  have zm (k : K) : ‖z k‖ = 1 := by
    have e := unit (0+t) k
    rwa [step, norm_mul, unit, one_mul] at e
  have tr (k : K) (j : J) : X (j+t) k = X j k * z k := by
    unfold X
    rw [step]
    ring
  have inner (k : K) : (∑ l, ∑ j, X j k * star (X j l)) =
      (Fintype.card J : ℂ) * (‖c k‖^2 : ℝ) := by
    rw [sum_eq_single_of_mem k (mem_univ _)]
    · have diag (j : J) : X j k * star (X j k) = (‖c k‖^2 : ℝ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp [X, unit]
      simp only [diag, sum_const, card_univ, nsmul_eq_mul]
    · intro l _ ne
      exact column_orthogonality (fun j => X j k) (fun j => X j l)
        t (z k) (z l) (tr k) (tr l) (zm l) (fun e => ne (distinct e.symm))
  have expand (j : J) : ((‖∑ k, X j k‖^2 : ℝ) : ℂ) =
      ∑ k, ∑ l, X j k * star (X j l) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
      star_sum, sum_mul]
    simp only [mul_sum]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  change (∑ j, ((‖∑ k, X j k‖^2 : ℝ) : ℂ)) = _
  simp only [expand]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [sum_comm, inner]

/-- A globally bounded response supplies the coefficient hypothesis used in
M3.certified_readout. In fact a bound on one nonaliasing grid suffices. -/
theorem energy_and_residual (F : J → K → ℂ) (c : K → ℂ) (t : J) (z : K → ℂ)
    (step : ∀ j k, F (j+t) k = F j k * z k)
    (unit : ∀ j k, ‖F j k‖ = 1) (distinct : Function.Injective z)
    (bounded : ∀ j, ‖∑ k, F j k * c k‖ ≤ 1) :
    (∑ k, ‖c k‖^2 ≤ 1) ∧ ∀ r : K → ℂ, ‖∑ k, r k * c k‖ ≤ Real.sqrt (∑ k, ‖r k‖^2) := by
  have energy : ∑ k, ‖c k‖^2 ≤ 1 := by
    have pos : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
    apply le_of_mul_le_mul_left _ pos
    rw [← discrete_parseval F c t z step unit distinct]
    calc
      _ ≤ ∑ _j : J, (1 : ℝ) := by
        exact sum_le_sum fun j _ => by
          have h := bounded j
          nlinarith [norm_nonneg (∑ k, F j k * c k)]
      _ = _ := by simp
  refine ⟨energy, fun r => PvBQP.M3.residual_bound r c _ (Real.sqrt_nonneg _) ?_ energy⟩
  rw [Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]

#print axioms discrete_parseval
#print axioms energy_and_residual
end PvBQP.JetEnergy
