import PvBQP.WQRecursive

/-! M2. The integer tests used to choose between returning zero and
evaluating the exact sum. Width estimates apply to the exact branch. -/
namespace PvBQP.WQDecision
open Finset

def Certificate (e p t : ℕ) : Prop := 2^(e+p) * 7^t ≤ (8 : ℕ)^t

theorem test (e p t : ℕ) (h : Certificate e p t) :
    (2 : ℝ)^e * (7/8)^t ≤ (2^p)⁻¹ := by
  unfold Certificate at h
  have h' : (2 : ℝ)^(e+p) * 7^t ≤ 8^t := by exact_mod_cast h
  rw [pow_add] at h'
  rw [div_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (2 : ℝ)^e * 2^p * 7^t := by ring
    _ ≤ _ := by rw [one_mul]; exact h'

/-- The sixth power suffices for a factor of two. -/
theorem width (e p t : ℕ) (bad : ¬ Certificate e p t) : t < 6*(e+p) := by
  by_contra! le
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
  apply bad
  unfold Certificate
  rw [pow_add 7, pow_add 8, ← mul_assoc, pow_mul 7, pow_mul 8, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (Nat.pow_le_pow_left (by decide) _)

theorem polynomial_width (e p t N : ℕ) (bad : ¬ Certificate e p t)
    (cap : 2^e ≤ N) : 2^t ≤ (N * 2^p)^6 := by
  calc
    _ ≤ (2 : ℕ)^(6*(e+p)) := pow_le_pow_right₀ (by decide) (width e p t bad).le
    _ = (2^e * 2^p)^6 := by rw [Nat.mul_comm 6, pow_mul, pow_add]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ cap) _

/-- Assemble the envelope with the integer test on actual packed tables. -/
theorem pauli {W I : Type} [AddCommGroup W] [Fintype W] [Fintype I] [DecidableEq I]
    {R : I → Type} [∀ i, AddCommGroup (R i)] [∀ i, Fintype (R i)]
    (L : W →+ (∀ i, R i)) (onto : Function.Surjective L)
    (f : W → ℂ) (g : ∀ i, R i → ℝ) (major : ∀ w, ‖f w‖ ≤ ∏ i, g i (L w i))
    (d : I → ℕ) (nonneg : ∀ i z, 0 ≤ g i z)
    (rate : ∀ i, WQPacking.avg (g i) ≤ (7/8)^(d i))
    (κ : ℂ) (e p : ℕ) (cap : ‖κ‖ * Fintype.card W ≤ 2^e) :
    let t := ∑ i, d i
    let E := κ * ∑ w, f w
    (Certificate e p t ∧ ‖E‖ ≤ ((2 : ℝ)^p)⁻¹) ∨
      (¬ Certificate e p t ∧ t < 6*(e+p)) := by
  by_cases h : Certificate e p (∑ i, d i)
  · exact Or.inl ⟨h,(WQPacking.envelope L onto f g major d nonneg rate κ e cap).trans
      (test e p _ h)⟩
  · exact Or.inr ⟨h,width e p _ h⟩

theorem promise (e t : ℕ) (E : ℂ) (gap : 1/3 ≤ ‖E‖)
    (bound : ‖E‖ ≤ 2^e * (7/8)^t) :
    ¬ Certificate e 2 t ∧ t < 6*(e+2) := by
  have no : ¬ Certificate e 2 t := by
    intro h
    have m := gap.trans (bound.trans (test e 2 t h))
    norm_num at m
  exact ⟨no, width _ _ _ no⟩

theorem small_exponential (q : ℕ) (x : ℝ) (large : (q : ℝ) ≤ x) :
    Real.exp (-x) ≤ ((2 : ℝ)^q)⁻¹ := by
  have exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [Real.exp_neg]
  have b : (2 : ℝ)^q ≤ Real.exp x := by
    apply (pow_le_pow_left₀ (by norm_num) exp q).trans
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.mpr large
  simpa only [one_div] using one_div_le_one_div_of_le (show 0 < (2 : ℝ)^q by positivity) b

/-- The cut estimate bounds squared modulus. The threshold comparison
takes this square into account before rescaling. -/
theorem high_cut (e p r : ℕ) (η A : ℝ) (a z : ℂ) (cap : ‖a‖ ≤ 2^e)
    (pos : 0 < A) (wide : ((e+p : ℕ) : ℝ) * A ≤ η^2*r)
    (cut : ‖z‖^2 ≤ Real.exp (-2*η^2*r/A)) :
    ‖a*z‖ ≤ ((2 : ℝ)^p)⁻¹ := by
  have h : ‖z‖ ≤ Real.exp (-(η^2*r/A)) := by
    have eq : Real.exp (-2*η^2*r/A) = Real.exp (-(η^2*r/A))^2 := by
      rw [sq (Real.exp _), ← Real.exp_add]
      congr 1
      ring
    rw [eq] at cut
    nlinarith [Real.exp_pos (-(η^2*r/A))]
  have low := h.trans (small_exponential (e+p) _ ((le_div_iff₀ pos).mpr wide))
  simpa using WQRecursive.rescale a z 0 e p cap (by simpa using low)

theorem high_compatibility (e p d : ℕ) (η A : ℝ) (a z : ℂ) (cap : ‖a‖ ≤ 2^e)
    (pos : 0 < A) (upper : η ≤ A) (wide : ((e+p : ℕ) : ℝ) * A ≤ d*η)
    (mass : ‖z‖ ≤ (1-η/A)^d) : ‖a*z‖ ≤ ((2 : ℝ)^p)⁻¹ := by
  have h := WQRecursive.drop (η/A) d (e+p) ((div_le_one pos).mpr upper)
    (by rw [← mul_div_assoc]; exact (le_div_iff₀ pos).mpr wide)
  simpa using WQRecursive.rescale a z 0 e p cap (by simpa using mass.trans h)

/-- A=1 gives the atom case. A=k gives the parity case. -/
theorem exact_width (η A H k r d : ℝ) (lo : 0 ≤ η) (hi : η ≤ 1)
    (kd : 0 ≤ k) (dd : 0 ≤ d)
    (small : d*η ≤ A*H) (short : r*η^2 ≤ A*H) :
    (2*k*r + 2*r + d)*η^2 ≤ (2*k+3)*A*H := by
  have h : d*η^2 ≤ A*H := by nlinarith [mul_nonneg dd (mul_nonneg lo (sub_nonneg.mpr hi))]
  nlinarith [mul_le_mul_of_nonneg_left short kd]

theorem dual_width (H r d : ℝ) (dd : 0 ≤ d)
    (small : d*(1/8) ≤ H) (short : r*(1/8)^2 ≤ H) :
    2*2*r + 2*r + d ≤ 448*H := by
  have h := exact_width (1/8) 1 H 2 r d (by norm_num) (by norm_num) (by norm_num)
    dd (by linarith) (by linarith)
  linarith

theorem squared_test (B : ℝ) (pos : 0 ≤ B) (e : ℕ) : B ≤ 2^e ↔ B^2 ≤ 4^e := by
  have h : (4 : ℝ)^e = ((2 : ℝ)^e)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [h]
  exact (sq_le_sq₀ pos (by positivity)).symm

#print axioms pauli
#print axioms exact_width
#print axioms dual_width
end PvBQP.WQDecision
