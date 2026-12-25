import Mathlib

/-! M3. Certified readout from a finite table of complex Fourier rows. -/
namespace PvBQP.M3
open Finset

variable {K J : Type} [Fintype K] [Fintype J]

/-- Bilinear pairing, so the table and the weights need no conjugation. -/
theorem residual_bound (r c : K → ℂ) (R : ℝ) (hn : 0 ≤ R)
    (hr : ∑ k, ‖r k‖ ^ 2 ≤ R ^ 2) (hc : ∑ k, ‖c k‖ ^ 2 ≤ 1) :
    ‖∑ k, r k * c k‖ ≤ R := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun k => ‖r k‖) (fun k => ‖c k‖)
  have aux : (∑ k, ‖r k‖ * ‖c k‖) ^ 2 ≤ R ^ 2 := by
    calc
      _ ≤ (∑ k, ‖r k‖ ^ 2) * ∑ k, ‖c k‖ ^ 2 := h
      _ ≤ R ^ 2 * 1 := mul_le_mul hr hc (by positivity) (sq_nonneg R)
      _ = _ := mul_one _
  calc
    _ ≤ ∑ k, ‖r k * c k‖ := norm_sum_le _ _
    _ = ∑ k, ‖r k‖ * ‖c k‖ := by simp only [norm_mul]
    _ ≤ R := by nlinarith

/-- Each retained index can stand for a node and derivative order.
The scalar d is the phase i^(-q) multiplying the real normalized datum. -/
theorem certified_readout (F : J → K → ℂ) (w d : J → ℂ) (c : K → ℂ)
    (x y η : J → ℝ) (R : ℝ) (hn : 0 ≤ R)
    (table : ∀ j, d j * (x j : ℂ) = ∑ k, F j k * c k)
    (noise : ∀ j, |x j - y j| ≤ η j)
    (energy : ∑ k, ‖c k‖ ^ 2 ≤ 1)
    (cert : ∑ k, ‖(1 : ℂ) - ∑ j, w j * F j k‖ ^ 2 ≤ R ^ 2) :
    |(∑ k, c k).re - ∑ j, (w j * d j).re * y j| ≤
      R + ∑ j, |(w j * d j).re| * η j := by
  have exactRows : (∑ k, c k) - ∑ j, w j * (d j * (x j : ℂ)) =
      ∑ k, (1 - ∑ j, w j * F j k) * c k := by
    simp only [table, sub_mul, one_mul, sum_sub_distrib, sum_mul, mul_sum, mul_assoc]
    exact congrArg (fun z : ℂ => (∑ k, c k) - z) (Finset.sum_comm)
  have h : ‖(∑ k, c k) - ∑ j, w j * (d j * (x j : ℂ))‖ ≤ R := by
    rw [exactRows]
    exact residual_bound _ _ _ hn cert energy
  have base : |(∑ k, c k).re - ∑ j, (w j * d j).re * x j| ≤ R := by
    have b := (Complex.abs_re_le_norm _).trans h
    change |Complex.reCLM ((∑ k, c k) - ∑ j, w j * (d j * (x j : ℂ)))| ≤ R at b
    rw [map_sub, map_sum Complex.reCLM (fun j => w j * (d j * (x j : ℂ))) univ] at b
    simpa only [Complex.reCLM_apply, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using b
  have perturb : |(∑ j, (w j * d j).re * x j) - ∑ j, (w j * d j).re * y j| ≤
      ∑ j, |(w j * d j).re| * η j := by
    rw [← sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j _
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (noise j) (abs_nonneg _)
  exact (abs_sub_le _ (∑ j, (w j * d j).re * x j) _).trans (add_le_add base perturb)

/-- Numerical part of the arbitrary-node bound, with rounded weights.
B can be set to M^(d-1) for d distinct grid nodes. -/
theorem rounded_interpolation (w v x y : J → ℂ) (B η α : ℝ)
    (hw : ∀ j, ‖w j‖ ≤ B) (hn : 0 ≤ B) (hv : ∀ j, ‖v j - w j‖ ≤ α)
    (hy : ∀ j, ‖y j‖ ≤ 1) (he : ∀ j, ‖y j - x j‖ ≤ η) :
    ‖(∑ j, v j * y j) - ∑ j, w j * x j‖ ≤
      (Fintype.card J : ℝ) * (B * η + α) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : J, (B * η + α) := by
      refine sum_le_sum ?_
      intro j _
      rw [show v j * y j - w j * x j =
        w j * (y j - x j) + (v j - w j) * y j by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul (hw j) (he j) (norm_nonneg _) hn)
        ((mul_le_of_le_one_right (norm_nonneg _) (hy j)).trans (hv j))
    _ = _ := by simp [mul_add]

/-- The algebra of a successful relative fold. The rotations on the joint
commuting axes act by an additive family a ↦ R a. The two supplied
angle vectors are the input and the signed, transported angles. -/
theorem relative_fold {G A : Type} [Group G] [AddCommGroup A] (R : A → G)
    (add : ∀ a b, R (a+b) = R a * R b) (O : G) (a b : A)
    (transport : O * R a * O⁻¹ = R b) : (R a)⁻¹ * O * R a = R (b-a) * O := by
  have eq : R a * R (b-a) = R b := by
    rw [← add]
    congr 1
    abel
  have aux : O * R a = R b * O := by
    rw [← transport, mul_assoc, inv_mul_cancel, mul_one]
  rw [mul_assoc, aux, ← eq, mul_assoc, inv_mul_cancel_left]

#print axioms relative_fold
#print axioms residual_bound
#print axioms certified_readout
#print axioms rounded_interpolation
end PvBQP.M3
