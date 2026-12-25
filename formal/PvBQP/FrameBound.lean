import PvBQP.Frame
import PvBQP.M6

/-! M6. Apply the ordered cofactor frame to each row of a mixed approximation.
The multiplicity from ordering a minor appears on both sides and cancels. -/
namespace PvBQP.M6
open PvBQP.Frame

variable {B : Type*} [Fintype B] {d : ℕ}
variable (V : Matrix (Fin d) B ℂ)
variable (hv : ∀ i k, (∑ j, V i j * star (V k j)) = if i = k then 1 else 0)

noncomputable def coord (w : B → ℂ) (i : Fin d) : ℂ :=
  ∑ j, w j * star (V i j)

noncomputable def residual (w : B → ℂ) (j : B) : ℂ :=
  w j - ∑ i, coord V w i * V i j

include hv in
theorem residual_orth (w : B → ℂ) (k : Fin d) :
    (∑ j, residual V w j * star (V k j)) = 0 := by
  simp only [residual, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hv]
  simp [coord]

include hv in
theorem ordered_energy (w : B → ℂ) :
    (∑ p : Fin (d+1) → B, ‖∑ k, cofactor V p k * w (p k)‖^2) =
      (Fintype.card (Equiv.Perm (Fin (d+1))) : ℝ) * ∑ j, ‖residual V w j‖^2 := by
  refine frame_energy V w (residual V w) (coord V w) ?_ hv (residual_orth V hv w) ?_
  · intro j
    exact (sub_add_cancel _ _).symm
  · intro i
    have h := congrArg (star : ℂ → ℂ) (residual_orth V hv w i)
    simpa only [star_sum, star_mul, star_star, star_zero] using h

include hv in
theorem residual_le (w : B → ℂ) :
    ∑ j, ‖residual V w j‖^2 ≤ ∑ j, ‖w j‖^2 := by
  let u := residual V w
  have diag : (∑ j, u j * star (w j)) = ∑ j, u j * star (u j) := by
    have zero : (∑ j, u j * star (∑ i, coord V w i * V i j)) = 0 := by
      simp only [star_sum, star_mul, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, u, residual_orth V hv, zero_mul, Finset.sum_const_zero]
    calc
      _ = ∑ j, u j * star (w j) - ∑ j, u j * star (∑ i, coord V w i * V i j) :=
        by rw [zero, sub_zero]
      _ = _ := by rw [← Finset.sum_sub_distrib]; simp only [← mul_sub, ← star_sub, u, residual]
  have energy : ‖∑ j, u j * star (w j)‖ = ∑ j, ‖u j‖^2 := by
    rw [diag]
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have bound : 2 * (∑ j, ‖u j‖^2) ≤ (∑ j, ‖u j‖^2) + ∑ j, ‖w j‖^2 := by
    calc
      _ ≤ 2 * ∑ j, ‖u j * star (w j)‖ := by
        rw [← energy]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ _ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul, norm_star]
        nlinarith [sq_nonneg (‖u j‖ - ‖w j‖)]
  change ∑ j, ‖u j‖^2 ≤ ∑ j, ‖w j‖^2
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A : Type*} [Fintype A] (e : A → E →ₗ[ℂ] ℂ)
variable (parseval : ∀ v : E, ‖v‖^2 = ∑ a, ‖e a v‖^2)

include hv parseval in
theorem ordered_bessel (R : B → E) :
    ∑ p : Fin (d+1) → B, ‖∑ k, cofactor V p k • R (p k)‖^2 ≤
    (Fintype.card (Equiv.Perm (Fin (d+1))) : ℝ) * ∑ j, ‖R j‖^2 := by
  simp only [parseval, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j a => ‖e a (R j)‖^2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [ordered_energy V hv (fun j => e a (R j))]
  exact mul_le_mul_of_nonneg_left (residual_le V hv _) (by positivity)

omit [Fintype B] in
theorem kill_network (U : Fin d → E) (p : Fin (d+1) → B) :
    (∑ k, cofactor V p k • ∑ i, V i (p k) • U i) = 0 := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, kernel, zero_smul, Finset.sum_const_zero]

variable {L I : Type*} [Fintype L] [Fintype I]

include hv parseval in
/-- The dictionary must control only (d+1) times the terms in one entry.
The right factor V of the network is shared across rows. The projection
error on the left can subsequently be bounded by a singular-value tail. -/
theorem cofactor_bound (D : Set E) (closed : ∀ a : ℂ, ∀ x ∈ D, a • x ∈ D)
    (c : E) (δ : ℝ)
    (gap : ∀ g : Fin (d+1) → L → E, (∀ k l, g k l ∈ D) →
      δ ≤ ‖c - ∑ k, ∑ l, g k l‖^2)
    (W : I → B → ℂ) (G : I → B → L → E) (U : I → Fin d → E) (R : I → B → E)
    (atoms : ∀ i j l, G i j l ∈ D)
    (split : ∀ i j, W i j • c = (∑ l, G i j l) + (∑ t, V t j • U i t) + R i j) :
    δ * (∑ i, ∑ j, ‖residual V (W i) j‖^2) ≤ ∑ i, ∑ j, ‖R i j‖^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have pos : 0 < (Fintype.card (Equiv.Perm (Fin (d+1))) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin (d+1))))
  apply le_of_mul_le_mul_left _ pos
  rw [mul_left_comm, ← ordered_energy V hv]
  apply le_trans _ (ordered_bessel V hv e parseval (R i))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  exact eliminate_row D closed c δ gap (fun k => W i (p k))
    (fun k => G i (p k)) (fun k => ∑ t, V t (p k) • U i t)
    (fun k => R i (p k)) (fun k => atoms i (p k))
    (fun k => split i (p k)) (cofactor V p) (kill_network V (U i) p)

#print axioms ordered_energy
#print axioms residual_le
#print axioms ordered_bessel
#print axioms kill_network
#print axioms cofactor_bound
end PvBQP.M6
